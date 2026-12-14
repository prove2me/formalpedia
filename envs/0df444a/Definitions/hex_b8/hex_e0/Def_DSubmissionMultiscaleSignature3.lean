-- Prove2me | Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
-- name    : DSubmissionMultiscaleSignature3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:50:50.71092+00:00
-- url     : https://prove2.me/theorems/b8e016aa-ef13-5a75-8867-4e5be3bc924e
-- title:
--   D module Submission.Multiscale.Signature
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2

set_option autoImplicit false

/-! # Free rectangle keys and the free mask identity

A free pair `(v, w)` (odd distance) chooses in every block its first separating
form tuple and then its first admissible flip for the source. Together with
the difference set and the common letters this is the pair's key. The free
masks indexed by keys sum to `freeTarget`, and each mask is a product of a
source predicate, a destination predicate and a function of the difference
`v + w` only: an XOR convolution kernel on the letters of the difference set. -/

namespace Multiscale
open OAI.PowerSaving.Binary Finset

namespace Shape
variable {S : Shape} (B : S.Banks)

/-- A free rectangle key. -/
structure Key (S : Shape) where
  D : Finset (Fin S.L)
  form : Fin S.d → ℕ
  flip : Fin S.d → ℕ
  common : S.Label
deriving DecidableEq

/-- The form tuple of block `i` at local difference size `s` and index `k`. -/
def Banks.formAt (i s k : ℕ) : ∀ p : Fin S.L, S.Letter p := (B.forms i s).getD k 0
def Banks.flipAt (i s k : ℕ) : Fin S.L → F := (B.flips i s).getD k 0

/-- The local difference set of a key in block `i`. -/
def Key.local (σ : S.Key) (i : ℕ) : Finset (Fin S.L) := σ.D ∩ S.block i

/-- The block form tuple selected by a key. -/
def Banks.keyForm (σ : S.Key) (i : Fin S.d) : ∀ p : Fin S.L, S.Letter p :=
  B.formAt i (σ.local i).card (σ.form i)

/-- The block flip selected by a key. -/
def Banks.keyFlip (σ : S.Key) (i : Fin S.d) : Fin S.L → F :=
  B.flipAt i (σ.local i).card (σ.flip i)

/-- The global colouring of a key: each position uses its own block's choice. -/
def Banks.keyColouring (σ : S.Key) : S.Colouring where
  form p := B.keyForm σ ⟨S.blk p, S.blk_lt p⟩ p
  flip p := B.keyFlip σ ⟨S.blk p, S.blk_lt p⟩ p

/-- A free pair has a first form and a first flip in every block. -/
def Banks.Covered (v w : S.Label) : Prop :=
  ∀ i : Fin S.d, ∃ k, B.firstForm v w i = some k ∧
    (B.firstFlip (B.formAt i (S.localDiff v w i).card k) v (S.localDiff v w i) i).isSome

/-- The key of a pair (junk indices when not covered). -/
def Banks.sig (v w : S.Label) : S.Key where
  D := S.diff v w
  form i := (B.firstForm v w i).getD 0
  flip i := (B.firstFlip (B.formAt i (S.localDiff v w i).card ((B.firstForm v w i).getD 0)) v
    (S.localDiff v w i) i).getD 0
  common p := if p ∈ S.diff v w then 0 else v p

/-- The free mask of one key. -/
noncomputable def Banks.freeMask (σ : S.Key) (v w : S.Label) : ℚ :=
  open Classical in
  if Odd (S.diff v w).card ∧ B.Covered v w ∧ B.sig v w = σ then
    -ChargedMask.P S.r S.p₀ (S.diff v w) else 0

/-- All keys of the shape. -/
noncomputable def Banks.keys : Finset S.Key :=
  (univ : Finset (S.Label × S.Label)).image fun vw => B.sig vw.1 vw.2

/-- The free masks realize the free correction exactly. -/
theorem Banks.freeMask_sum (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (v w : S.Label) :
    ∑ σ ∈ B.keys, B.freeMask σ v w = S.freeTarget v w := by
  classical
  unfold freeTarget
  by_cases ho : Odd (S.diff v w).card
  · rw [if_pos ho, Finset.sum_eq_single (B.sig v w)]
    · unfold Banks.freeMask; rw [if_pos ⟨ho, hcov v w ho, rfl⟩]
    · intro τ _ hτ
      unfold Banks.freeMask
      rw [if_neg]
      rintro ⟨-, -, h⟩
      exact hτ h.symm
    · intro h
      exact absurd (mem_image.mpr ⟨(v, w), mem_univ _, rfl⟩) h
  · rw [if_neg ho]
    refine sum_eq_zero fun τ _ => ?_
    unfold Banks.freeMask
    rw [if_neg]
    exact fun h => ho h.1

/-! ## The rectangle form of one mask -/

/-- A key is normalized: its common letters vanish on the difference set. -/
def Key.Valid (σ : S.Key) : Prop := Odd σ.D.card ∧ ∀ p ∈ σ.D, σ.common p = 0

/-- Sources of a key: the common letters off `D`, and in every block the key's
flip is the first admissible one for the key's form tuple. -/
def Banks.Src (σ : S.Key) (v : S.Label) : Prop :=
  (∀ p ∉ σ.D, v p = σ.common p) ∧
    ∀ i : Fin S.d, B.firstFlip (B.keyForm σ i) v (σ.local i) i = some (σ.flip i)

/-- Destinations of a key: the common letters off `D` and blue on `D`. -/
def Banks.Dst (σ : S.Key) (w : S.Label) : Prop :=
  (∀ p ∉ σ.D, w p = σ.common p) ∧ ∀ p ∈ σ.D, (B.keyColouring σ).colour p (w p) = 1

/-- The difference kernel: support exactly `D`, and in every block the key's form
tuple is the first separating one. -/
def Banks.Kernel (σ : S.Key) (Δ : S.Label) : Prop :=
  (∀ p, p ∈ σ.D ↔ Δ p ≠ 0) ∧
    ∀ i : Fin S.d, (B.forms i (σ.local i).card).findIdx?
      (fun ℓ => decide (∀ p ∈ σ.local i, dot (ℓ p) (Δ p) = 1)) = some (σ.form i)

theorem letter_add_eq_zero__mb13f40 {α : Type*} (x y : Space α) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + y + y := by rw [add_assoc, binary_cancel, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl; exact binary_cancel x

theorem Key.ext' {σ τ : S.Key} (h1 : σ.D = τ.D) (h2 : σ.form = τ.form)
    (h3 : σ.flip = τ.flip) (h4 : σ.common = τ.common) : σ = τ := by
  cases σ; cases τ; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

theorem Banks.firstForm_eq (v w : S.Label) (i : ℕ) :
    B.firstForm v w i = (B.forms i (S.localDiff v w i).card).findIdx?
      (fun ℓ => decide (∀ p ∈ S.localDiff v w i, dot (ℓ p) ((fun p => v p + w p) p) = 1)) :=
  rfl

theorem mem_diff_iff (v w : S.Label) (p : Fin S.L) :
    p ∈ S.diff v w ↔ v p + w p ≠ 0 := by
  simp [diff, letter_add_eq_zero__mb13f40]

/-- The element at a found index satisfies the predicate. -/
theorem getD_of_findIdx__gb13f40? {α : Type*} {xs : List α} {q : α → Bool} {k : ℕ} (d : α)
    (h : xs.findIdx? q = some k) : q (xs.getD k d) = true := by
  obtain ⟨hlen, hq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rwa [List.getD_eq_getElem _ _ hlen]

theorem Banks.dst_of_src' (σ : S.Key) (v w : S.Label) (hs : B.Src σ v)
    (hk : B.Kernel σ (fun p => v p + w p)) (hw : ∀ p ∉ σ.D, w p = σ.common p) :
    B.Dst σ w := by
  refine ⟨hw, fun p hp => ?_⟩
  let i : Fin S.d := ⟨S.blk p, S.blk_lt p⟩
  have hpl : p ∈ σ.local i := by simp [Key.local, block, hp, i]
  have hadm := of_decide_eq_true (getD_of_findIdx__gb13f40? (0 : Fin S.L → F) (hs.2 i))
  have hsep := of_decide_eq_true (getD_of_findIdx__gb13f40? (0 : ∀ p : Fin S.L, S.Letter p) (hk.2 i))
  have h0 := hadm.1 p hpl
  have h1 := hsep p hpl
  change dot (B.keyForm σ i p) (w p) + B.keyFlip σ i p = 1
  change dot (B.keyForm σ i p) (v p) + B.keyFlip σ i p = 0 at h0
  change dot (B.keyForm σ i p) (v p + w p) = 1 at h1
  have hw' : w p = v p + (v p + w p) := by
    rw [← add_assoc, binary_cancel, zero_add]
  rw [hw', dot_add_right, add_right_comm, h0, zero_add, h1]

/-- Each free mask is a source predicate times a destination predicate times a
kernel on the difference, scaled by `-P(D)`. -/
theorem Banks.freeMask_rect (σ : S.Key) (v w : S.Label) :
    open Classical in
    B.freeMask σ v w =
      if σ.Valid ∧ B.Src σ v ∧ B.Dst σ w ∧ B.Kernel σ (fun p => v p + w p) then
        -ChargedMask.P S.r S.p₀ σ.D else 0 := by
  classical
  unfold Banks.freeMask
  by_cases h : Odd (S.diff v w).card ∧ B.Covered v w ∧ B.sig v w = σ
  · rw [if_pos h]
    obtain ⟨hodd, hcov, rfl⟩ := h
    have hsrc : B.Src (B.sig v w) v := by
      refine ⟨fun p hp => ?_, fun i => ?_⟩
      · simp [Banks.sig] at hp ⊢; simp [hp]
      · obtain ⟨k, hk, hs⟩ := hcov i
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
        change B.firstFlip (B.formAt i (S.localDiff v w i).card ((B.firstForm v w i).getD 0)) v
            (S.localDiff v w i) i = some ((B.firstFlip (B.formAt i (S.localDiff v w i).card
              ((B.firstForm v w i).getD 0)) v (S.localDiff v w i) i).getD 0)
        rw [hk]; simp only [Option.getD_some]; rw [hj]; rfl
    have hker : B.Kernel (B.sig v w) (fun p => v p + w p) := by
      refine ⟨fun p => mem_diff_iff v w p, fun i => ?_⟩
      obtain ⟨k, hk, -⟩ := hcov i
      have := B.firstForm_eq v w i
      rw [hk] at this
      change _ = some ((B.firstForm v w i).getD 0)
      rw [hk]; exact this.symm
    have hw : ∀ p ∉ (B.sig v w).D, w p = (B.sig v w).common p := by
      intro p hp
      simp [Banks.sig] at hp ⊢; simp [hp]
      simpa [diff, eq_comm] using hp
    rw [if_pos ⟨⟨hodd, fun p hp => by simp [Banks.sig] at hp ⊢; simp [hp]⟩, hsrc,
      B.dst_of_src' _ v w hsrc hker hw, hker⟩]
    rfl
  · rw [if_neg h, if_neg]
    rintro ⟨hv, hs, -, hk⟩
    apply h
    have hD : S.diff v w = σ.D := by
      ext p; rw [mem_diff_iff, hk.1 p]
    have hL : ∀ i, S.localDiff v w i = σ.local i := fun i => by
      simp [localDiff, Key.local, hD]
    have hF : ∀ i : Fin S.d, B.firstForm v w i = some (σ.form i) := fun i => by
      rw [B.firstForm_eq, hL]; exact hk.2 i
    refine ⟨hD ▸ hv.1, fun i => ⟨σ.form i, hF i, ?_⟩, ?_⟩
    · rw [hL]; exact Option.isSome_iff_exists.mpr ⟨_, hs.2 i⟩
    · apply Key.ext'
      · exact hD
      · funext i; simp [Banks.sig, hF i]
      · funext i
        change (B.firstFlip (B.formAt i (S.localDiff v w i).card ((B.firstForm v w i).getD 0)) v
          (S.localDiff v w i) i).getD 0 = σ.flip i
        rw [hF i, hL]; simp only [Option.getD_some]
        exact congrArg (·.getD 0) (hs.2 i)
      · funext p
        by_cases hp : p ∈ σ.D
        · simp [Banks.sig, hD, hp, hv.2 p hp]
        · simp [Banks.sig, hD, hp, hs.1 p hp]

/-- On a valid key, membership in a source and a kernel hit already make the
partner a destination. -/
theorem Banks.dst_of_src (σ : S.Key) (v w : S.Label) (hs : B.Src σ v)
    (hk : B.Kernel σ (fun p => v p + w p)) (hw : ∀ p ∉ σ.D, w p = σ.common p) :
    B.Dst σ w :=
  B.dst_of_src' σ v w hs hk hw

end Shape
end Multiscale


