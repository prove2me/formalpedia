-- Prove2me | Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay
-- name    : CatalanHashing_Dynamic_ResidentOverlay
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T14:39:17.098155+00:00
-- url     : https://prove2.me/theorems/6a5295d7-3149-5a5c-8f9a-a6d77c534b2e
-- title:
--   An immutable resident lookup filtered by one-word deletion records
-- statement:
--   Each scan round returns a block of resident words followed by four auxiliary cells. The fourth auxiliary lane stores a fingerprint and an occupied bit. A descriptor hit certifies a resident miss. An empty cell or a full cycle releases the raw immutable lookup when the descriptor is absent. An insertion hit retains priority. The representation invariant describes the raw array answers and the physical deletion payload at every observed prefix.
-- source:
--   An alternative resident-deletion encoding for the window construction in Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §8.2, https://arxiv.org/html/2611.05235v1#S8.SS2 . The deterministic polynomial seed selection is an additional argument.

import Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed

namespace CatalanHashing.Dynamic.ResidentOverlay
open WindowRouting WindowCharges WindowKernels BufferedRows ResidentSeed

/-- A deletion slot carries the seed fingerprint and an occupied bit. -/
noncomputable def encode {w b : ℕ} (seed : Word w) : Option (Key w) → Cell w (b+2)
  | none => (0,0)
  | some k => (fingerprint seed k,1)

/-- The last word of each complete parallel scan round is from the deletion lane. -/
def fourth {α : Type} (H : ℕ) (cells : List α) : List α :=
  (List.range (cells.length/(H+4))).filterMap fun j => cells[j*(H+4)+H+3]?

structure Core (G S w b : ℕ) where
  inspect : Key w → GlobalState w → ℕ → List (Cell w (b+2)) →
    Draw w (Option (Answer w) × Option (Answer w))
  finish : Key w → GlobalState w → ℕ → List (Cell w (b+2)) → Answer w → Access (slots G S) w (b+2)
  update : Op w → GlobalState w → Access (slots G S) w (b+2)
  rebuild : Op w → Memory (slots G S) w (b+2) → GlobalState w →
    Draw w (Memory (slots G S) w (b+2) × GlobalState w)

/-- A match suffices even for an external key. An empty slot or a complete
cycle releases the immutable table's answer. Pending insertions take precedence. -/
noncomputable def evidence {w b : ℕ} (G : ℕ) (seed : Word w) (k : Key w)
    (lane : List (Cell w (b+2))) (ans : Option (Answer w) × Option (Answer w)) : Evidence w :=
  ⟨ans.1, if encode seed (some k) ∈ lane then none else if encode seed none ∈ lane ∨ G ≤ lane.length then ans.2 else none, true,
    decide (encode seed (some k) ∈ lane)⟩

noncomputable def Core.tables {G S w b : ℕ} (C : Core G S w b) (H : ℕ) : Tables G S w (b+2) where
  inspect k g t cells := (C.inspect k g t cells).bind fun a =>
    .pure (evidence G (g.head?.getD 0) k (fourth H cells) a)
  finish := C.finish
  update := C.update
  rebuild := C.rebuild

/-- Scan the deletion lane to the first free slot and write an occupied word.
Called when the deleted key is an as-yet unrecorded resident. -/
noncomputable def appendRecord {G S w b : ℕ} (hm : 0 < slots G S) (t : ℕ)
    (seed : Word w) (k : Key w) (next : Access (slots G S) w (b+2)) :
    Access (slots G S) w (b+2) :=
  .probe (deletionSlots G S t hm) (fun c => decide (c.2 = 0)) fun
    | none => next
    | some (i,_) => .write i (encode seed (some k)) next

noncomputable def view {G w b : ℕ} (r : Overlay w) (occ : Occupancy G (records r))
    (seed : Word w) (q : Fin G) (n : ℕ) : List (Cell w (b+2)) :=
  (List.range n).map fun d => encode seed ((occ (shift q d)).map fun p => p.1.val)

/-- The raw lookup for a deleted resident may still find its original value.
Suppress this answer on a descriptor hit, even if the lane is complete. -/
noncomputable def rawFiltered {w : ℕ} (r : Overlay w) (k : Key w) : Answer w :=
  if k ∈ r.deleted then none else r.base.lookup k


/-- Reference observations for a single query. The fixed prefix schedule and
the physical machine are the ones used for the compiled table. -/
noncomputable def Core.snapshot {G S w b : ℕ} (C : Core G S w b) (H : ℕ)
    (hm : 0 < slots G S) (T B : ℕ) (σ : List (Op w)) (ω : Omega w)
    (i : Fin σ.length) (k : Key w) :=
  let p := before ((C.tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i
  let t := home (G*S) ω k
  (p.2.2,t,prefixes p.2.1 ((List.range (G*S)).map fun j => roundAddresses G S H t j hm) [])

/-- Representation invariant. Completed raw resident lookups read the immutable
snapshot, including its deleted entries. Only occupied lane words certify deletions. -/
noncomputable def rawAt {G S w b : ℕ} [NeZero G] (C : Core G S w b) (H : ℕ)
    (hm : 0 < slots G S) (T B : ℕ) (σ : List (Op w)) (ω : Omega w)
    (i : Fin σ.length) (k : Key w) : Prop :=
  let (g,t,snaps) := C.snapshot H hm T B σ ω i k
  let r := stateAt T σ i
  let seed := g.head?.getD 0
  let c := fun z : Key w => canonical G (ω (0,z))
  (r.base ≠ [] → seed = seedFor (keys r.base)) ∧
    (insert k (records r)).card < G ∧
    ∃ occ : Occupancy G (records r),
      IsCatalanPlacement (fun _ : records r => 1) (fun x => c x.val) occ ∧
      ∀ j (hj : j < snaps.length),
        let a := (C.inspect k g t snaps[j]).eval ω
        fourth H snaps[j] = view r occ seed (c k) (j+1) ∧
        (∀ v, a.1 = some v → v = r.inserted k) ∧
        (∀ v, a.2 = some v → v = r.base.lookup k) ∧
        (G*S ≤ j+1 → a.1.isSome ∧ (k ∉ records r → a.2.isSome))

/-- Raw insertion and immutable ARCH prefix deadlines. The last three lanes
used for low-load storage and the immutable main words have their own costs. -/
noncomputable def rawCostAt {G S w b : ℕ} (C : Core G S w b) (H : ℕ)
    (hm : 0 < slots G S) (T B : ℕ) (σ : List (Op w)) (ω : Omega w)
    (i : Fin σ.length) (a u β F : ℕ) : Prop :=
  let P := C.tables H
  let p := before (P.kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i
  let r := stateAt T σ i
  let X := staticCharge (G*S) r (liveBefore σ i) σ[i] ω
  let J := deadline G S H F r (liveBefore σ i) σ[i] ω
  match σ[i] with
  | .query k =>
    let (g,t,snaps) := C.snapshot H hm T B σ ω i k
    let rows := (List.range (G*S)).map fun j => roundAddresses G S H t j hm
    let endState := (firstDecision (P.inspect k g t) p.2.1 rows []).eval ω
    Covered G S t a u ((C.finish k g t endState.1 endState.2.1).eval B ω p.2.1).touched ∧
      ∀ j (hj : j < snaps.length),
        let v := (C.inspect k g t snaps[j]).eval ω
        (β ≤ j → v.1.isSome) ∧
          (r.inserted k = none → k ∉ records r → F * (X / H + 1) ≤ j → v.2.isSome)
  | op => ∃ t < G*S, Covered G S t (a+(J+1)*H) (u+J+1)
      (step (P.kernels H hm) T B p.1 ω op p.2.1 p.2.2).touched

end CatalanHashing.Dynamic.ResidentOverlay


