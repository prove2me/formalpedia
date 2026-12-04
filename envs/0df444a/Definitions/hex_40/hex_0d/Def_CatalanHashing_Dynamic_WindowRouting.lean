-- Prove2me | Definitions.hex_40.hex_0d.Def_CatalanHashing_Dynamic_WindowRouting
-- name    : CatalanHashing_Dynamic_WindowRouting
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T13:31:41.672206+00:00
-- url     : https://prove2.me/theorems/400d1dca-ec14-5bec-9dd0-e2d5da4b0998
-- title:
--   Resident fingerprints and query routing across deletions and reinsertions
-- statement:
--   At a rebuild the resident snapshot becomes the current live set and the insertion and deletion records are cleared. Between rebuilds a reference overlay records live insertions and which keys have been deleted. Only deleted keys belonging to the resident snapshot supply deletion descriptors. A query first accepts a live insertion. It may skip the static search if a deleted descriptor matches and resident descriptors in that home group are unique; otherwise it looks up the unflagged static value.
--
--   Two independent coordinates of the mission’s random oracle supply a home and a fingerprint. Fingerprints are the integer parts of $N^4 u$ for a uniform $u$ in the unit interval. The bad event for a deterministic snapshot is equality of fingerprints for some two distinct resident keys. The good-event charge counts a logical scan length only when that event does not occur.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, in particular the correctness argument preceding Lemma 8.3 and its fingerprint collision estimate. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_f7.hex_fe.Def_CatalanHashing_Dynamic_BufferRows

namespace CatalanHashing.Dynamic.WindowRouting

def keys {w : ℕ} (s : LiveSet w) : Finset (Key w) := (s.map Prod.fst).toFinset

/-- Reference state for the three logical tables. Only deleted resident keys
supply descriptors. The mathematical overlay does not consume machine storage. -/
structure Overlay (w : ℕ) where
  base : LiveSet w
  inserted : Key w → Answer w
  deleted : Finset (Key w)

def fresh {w : ℕ} (s : LiveSet w) : Overlay w := ⟨s,fun _ => none,∅⟩

def ordinary {w : ℕ} (r : Overlay w) : Op w → Overlay w
  | .query _ => r
  | .insert k v => {r with inserted := Function.update r.inserted k (some v)}
  | .delete k => {r with inserted := Function.update r.inserted k none,
                          deleted := insert k r.deleted}

def stateAt {w : ℕ} (T : ℕ) (σ : List (Op w)) : ℕ → Overlay w
  | 0 => fresh []
  | i+1 =>
    match σ[i]? with
    | none => stateAt T σ i
    | some op => if rebuildEpoch T σ i = rebuildEpoch T σ (i+1)
        then ordinary (stateAt T σ i) op else fresh (liveBefore σ (i+1))

noncomputable def bin (q : ℕ) (u : unitInterval) : ℕ := ⌊(q : ℝ) * (u : ℝ)⌋₊

noncomputable def home {w : ℕ} (m : ℕ) (ω : Omega w) (k : Key w) :=
  min (m-1) (bin m (ω (0,k)))

noncomputable def finger {w : ℕ} (N : ℕ) (ω : Omega w) (k : Key w) :=
  bin (N^4) (ω (1,k))

/-- A clear collision flag certifies descriptor uniqueness among residents
with the queried home. A live insertion takes precedence over the static result. -/
noncomputable def routed {w : ℕ} (r : Overlay w) (h f : Key w → ℕ) (k : Key w) : Answer w := by
  classical
  let clear := ∀ x ∈ keys r.base, ∀ y ∈ keys r.base,
    h x = h k → h y = h k → f x = f y → x = y
  let hit := ∃ z ∈ keys r.base, z ∈ r.deleted ∧ h z = h k ∧ f z = f k
  exact (r.inserted k).or (if clear ∧ hit then none else
    if k ∈ r.deleted then none else r.base.lookup k)

def bad {w : ℕ} (N : ℕ) (s : Finset (Key w)) : Set (Omega w) :=
  {ω | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ finger N ω x = finger N ω y}

noncomputable def goodCharge {w : ℕ} (N : ℕ) (s : Finset (Key w)) (ω : Omega w)
    (n : ℕ) : ℕ := by
  classical
  exact if ω ∈ bad N s then 0 else n

end CatalanHashing.Dynamic.WindowRouting


