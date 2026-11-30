-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.gU_good_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:20.184933+00:00
-- url     : https://prove2.me/submissions/6ae07c73-df95-4287-815e-837f402bba44

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_LevNorm_PlaceSys_gU_intM_mul
import Theorems.hex_94.hex_af.Thm_GlobalTheory_LevNorm_PlaceSys_gU_glO
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_scal_conj
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r) {σ : A →+* A}
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (hS : ∀ a ∈ S, σ a ∈ S) {Q : P} (hQ : σ (Z.e Q) = Z.e Q) {n : ℕ} (G : GL (Fin n) S)
    (m : GL (Fin n) A) (hm : m ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (h : IsScal (Z.O Q) (bc (Z.p Q) m)) :
    ∃ y : GL (Fin n) (Z.O Q), bc (Z.O Q).subtype y = bc (Z.p Q) m := by
  obtain ⟨s, hs, hsO⟩ := Z.exists_conj hS hQ
  obtain ⟨c, x, hc⟩ := h
  have hc' : (Z.p Q).mapMatrix (m : Matrix (Fin n) (Fin n) A) =
      (c : Z.K Q) • ((bc (Z.O Q).subtype x : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q)) := hc
  obtain ⟨y, hy⟩ := gU_scal_conj Z hs hsO G m hm c x hc'
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨1, Subsingleton.elim _ _⟩
  set X := ((bc (Z.O Q).subtype x : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q)) with hX
  set Xi := ((bc (Z.O Q).subtype x⁻¹ : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q)) with hXi
  set Y := ((bc (Z.O Q).subtype y : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q)) with hY
  set Yi := ((bc (Z.O Q).subtype y⁻¹ : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q)) with hYi
  have hXint : ∀ i j, X i j ∈ Z.O Q := fun i j => ((x : Matrix (Fin n) (Fin n) (Z.O Q)) i j).2
  have hXiint : ∀ i j, Xi i j ∈ Z.O Q := fun i j => (((x⁻¹ : GL (Fin n) (Z.O Q)) : Matrix (Fin n) (Fin n) (Z.O Q)) i j).2
  have hYint : ∀ i j, Y i j ∈ Z.O Q := fun i j => ((y : Matrix (Fin n) (Fin n) (Z.O Q)) i j).2
  have hYiint : ∀ i j, Yi i j ∈ Z.O Q := fun i j => (((y⁻¹ : GL (Fin n) (Z.O Q)) : Matrix (Fin n) (Fin n) (Z.O Q)) i j).2
  have hXXi : X * Xi = 1 := by rw [hXi, hX, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hYYi : Y * Yi = 1 := by rw [hYi, hY, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hsc : s c ≠ 0 := (map_ne_zero s).2 c.ne_zero
  set t : Z.K Q := (c : Z.K Q) * s c with ht
  have ht0 : t ≠ 0 := mul_ne_zero c.ne_zero hsc
  have hYX : t • X = Y := by
    have e : (c : Z.K Q) • X = (s c)⁻¹ • Y := hc'.symm.trans hy
    calc t • X = s c • ((c : Z.K Q) • X) := by rw [smul_smul, ht, mul_comm]
      _ = s c • ((s c)⁻¹ • Y) := by rw [e]
      _ = Y := by rw [smul_smul, mul_inv_cancel₀ hsc, one_smul]
  have hXY : t⁻¹ • Y = X := by rw [← hYX, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  let i0 : Fin n := ⟨0, hn⟩
  have htO : t ∈ Z.O Q := by
    have e : (Y * Xi) i0 i0 = t := by
      rw [← hYX, Matrix.smul_mul, hXXi, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← e]; exact gU_intM_mul _ hYint hXiint i0 i0
  have htiO : t⁻¹ ∈ Z.O Q := by
    have e : (X * Yi) i0 i0 = t⁻¹ := by
      rw [← hXY, Matrix.smul_mul, hYYi, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← e]; exact gU_intM_mul _ hXint hYiint i0 i0
  have hcO : (c : Z.K Q) ∈ Z.O Q ∧ (c : Z.K Q)⁻¹ ∈ Z.O Q := by
    rcases (Z.O Q).mem_or_inv_mem (c : Z.K Q) with h1 | h1
    · refine ⟨h1, ?_⟩
      have e : (c : Z.K Q)⁻¹ = s c * t⁻¹ := by
        rw [ht, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsc, one_mul]
      rw [e]; exact mul_mem (hsO _ h1) htiO
    · refine ⟨?_, h1⟩
      have e : (c : Z.K Q) = t * (s c)⁻¹ := by rw [ht, mul_assoc, mul_inv_cancel₀ hsc, mul_one]
      have h2 : (s c)⁻¹ ∈ Z.O Q := by rw [← map_inv₀]; exact hsO _ h1
      rw [e]; exact mul_mem htO h2
  obtain ⟨y', hy'⟩ := gU_glO _ ((c : Z.K Q) • X) ((c : Z.K Q)⁻¹ • Xi) (fun i j => mul_mem hcO.1 (hXint i j))
    (fun i j => mul_mem hcO.2 (hXiint i j))
    (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul, hXXi])
  exact ⟨y', Units.ext (hy'.trans hc'.symm)⟩
end GlobalTheory.LevNorm.PlaceSys
