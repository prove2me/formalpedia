-- Prove2me | Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges
-- name    : CatalanHashing_Dynamic_WindowCharges
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T14:22:59.763123+00:00
-- url     : https://prove2.me/theorems/918daabb-4d6b-5672-92f8-44e55168ef7a
-- title:
--   ARCH and deletion-table scan costs within a graveyard window
-- statement:
--   Fix the immutable resident snapshot at the start of a rebuild window. The static contribution is an ARCH lookup for an external key or for a resident whose original value is still the live value. The deletion contribution is the distance to the first empty slot in the unit-record table of deleted resident keys. Both use the same home-hash coordinate. Dividing a capped static home by the group size gives the canonical auxiliary home, including at the endpoint of the hash interval.
--
--   A query inspects $H=\lceil1/\varepsilon\rceil$ static cells per round. Its static or deletion search has comparison deadline
--
--   $$J=F\big(\lfloor X/H\rfloor+D+1\big),$$
--
--   where $X$ is the applicable ARCH cost, $D$ is the deletion-table distance, and $F$ is a fixed implementation constant. Separate bounds describe the insertion search, query maintenance and update footprints.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§4, 7.2 and 8.1–8.2, in particular the deletion-table scans and Lemma 8.3. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_6b.hex_f2.Def_CatalanHashing_Dynamic_WindowKernels
import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

namespace CatalanHashing.Dynamic.WindowCharges

open WindowRouting

def opKey {w : ℕ} : Op w → Key w
  | .insert k _ | .delete k | .query k => k

def residentLength {w : ℕ} (s : LiveSet w) (x : keys s) : ℕ :=
  itemLength x.val ((s.lookup x.val).getD [])

/-- A lookup in the immutable ARCH snapshot. An absent key uses its own
oracle coordinate as an independent negative probe. -/
noncomputable def archScan {w : ℕ} (m : ℕ) [NeZero m] (s : LiveSet w) (k : Key w)
    (ω : Omega w) : ℕ :=
  let len := residentLength s
  let h := fun x : keys s => ω (0,x.val)
  let c := fun x => canonical m (h x)
  queryCost len c (arch m len h) (if hk : k ∈ keys s then some ⟨k,hk⟩ else none)
    (canonical m (ω (0,k)))

/-- A static lookup is charged for an external key or for a resident whose
original value is still the live value. A reinsertion with a different value
must be resolved without charging the old resident's positive scan. -/
noncomputable def staticCharge {w : ℕ} (m : ℕ) (r : Overlay w) (live : LiveSet w)
    (op : Op w) (ω : Omega w) : ℕ :=
  if h : 0 < m then
    letI : NeZero m := ⟨h.ne'⟩
    match op with
    | .insert _ _ => 0
    | .query k | .delete k =>
      if k ∉ keys r.base ∨ r.base.lookup k = live.lookup k then archScan m r.base k ω else 0
  else 0

/-- Add the probe key to the distinct deleted resident keys. The augmented
unit-item table provides a common run witness for hits, misses and insertions. -/
noncomputable def descriptorRun {w : ℕ} (G : ℕ) (ds : Finset (Key w)) (k : Key w)
    (ω : Omega w) : ℕ :=
  if h : 0 < G then
    letI : NeZero G := ⟨h.ne'⟩
    let s := insert k ds
    runLengthHY G (fun _ : s => 1) (fun x => ω (0,x.val)) ⟨k,Finset.mem_insert_self ..⟩
  else 0

/-- Number of occupied cells before the first empty cell when scanning
forward from q. A full table gives the table size. -/
noncomputable def gap {G : ℕ} (O : Fin G → Prop) (q : Fin G) : ℕ := by
  classical
  exact ((List.range G).find? fun j => decide (¬O (shift q j))).getD G

/-- The first-empty offset in the unit-record table. The demand criterion makes
its occupancy independent of insertion order and of the stored fingerprints. -/
noncomputable def descriptorDistance {w : ℕ} (G : ℕ) (ds : Finset (Key w)) (k : Key w)
    (ω : Omega w) : ℕ :=
  if h : 0 < G then
    letI : NeZero G := ⟨h.ne'⟩
    gap (loadOccupied (fun _ : ds => 1) (fun x => canonical G (ω (0,x.val))))
      (canonical G (ω (0,k)))
  else 0

/-- Integer grouping of the capped static home gives exactly the canonical
group, including at the right endpoint of the unit interval. -/
theorem group_home {w G : ℕ} [NeZero G] (S : ℕ) (hS : 0 < S) (ω : Omega w) (k : Key w) :
    home (G*S) ω k / S = (canonical G (ω (0,k))).val := by
  have hg : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
  have last : (G*S-1)/S = G-1 := by
    have decomp : G*S-1 = (S-1)+(G-1)*S := by
      obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      rw [Nat.succ_mul]
      simp
      omega
    rw [decomp,Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt (by omega : S-1<S),zero_add]
  have binDiv : bin (G*S) (ω (0,k)) / S = bin G (ω (0,k)) := by
    unfold bin
    rw [←Nat.floor_div_natCast]
    congr 1
    push_cast
    field_simp
  change min (G*S-1) (bin (G*S) (ω (0,k))) / S = min (bin G (ω (0,k))) (G-1)
  rw [min_comm (bin G _) (G-1),←last,←binDiv]
  exact (show Monotone (fun n : ℕ => n/S) from fun _ _ h => Nat.div_le_div_right h).map_min

def records {w : ℕ} (r : Overlay w) := r.deleted ∩ keys r.base

/-- A zero-based round deadline for the static or deletion component. The
positive constant absorbs alignment and the empty cell at the end of a probe. -/
noncomputable def deadline {w : ℕ} (G S H F : ℕ) (r : Overlay w)
    (live : LiveSet w) (op : Op w) (ω : Omega w) : ℕ :=
  F * (staticCharge (G*S) r live op ω / H + descriptorDistance G (records r) (opKey op) ω + 1)

open BufferedRows WindowKernels

/-- Component-level bounds on one operation. For a query, β controls the
insertion search, and J controls the static/deletion alternative when no live
insertion exists. Only maintenance needs a separate footprint cover.
For updates the two comparison scans can also be used in the cover. -/
noncomputable def componentAt {G S w b : ℕ} (P : Tables G S w b) (H : ℕ)
    (hm : 0 < slots G S) (T B : ℕ) (σ : List (Op w)) (ω : Omega w)
    (i : Fin σ.length) (a u β J : ℕ) : Prop :=
  let p := before (P.kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i.val
  match σ[i] with
  | .query k =>
    let t := home (G*S) ω k
    let rows := (List.range (G*S)).map fun j => roundAddresses G S H t j hm
    let inspect := P.inspect k p.2.2 t
    let endState := (firstDecision inspect p.2.1 rows []).eval ω
    Covered G S t a u ((P.finish k p.2.2 t endState.1 endState.2.1).eval B ω p.2.1).touched ∧
      ∀ j (hj : j < (prefixes p.2.1 rows []).length),
        let e := (inspect (prefixes p.2.1 rows [])[j]).eval ω
        (β ≤ j → e.inserted.isSome) ∧
        ((stateAt T σ i).inserted k = none → J ≤ j →
          e.resident.isSome ∨ (e.clear && e.descriptorHit) = true)
  | op => ∃ t < G*S, Covered G S t (a + (J+1)*H) (u + J+1)
      (step (P.kernels H hm) T B p.1 ω op p.2.1 p.2.2).touched

end CatalanHashing.Dynamic.WindowCharges


