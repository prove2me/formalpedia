-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliCoordinates.rep_econj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:12:27.58905+00:00
-- url     : https://prove2.me/submissions/ec4c1e39-37e2-4be6-8ad9-73172e3f4534

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_c5.hex_7a.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_sup_sum
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_3f.hex_a2.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_rz_linear
import Theorems.hex_7b.hex_e7.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_good_rz
import Theorems.hex_ee.hex_2c.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_unitB_expand
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_46.hex_52.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_opV
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_sum
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CapelliCoordinates
section Parts
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Parts
section Sup
variable {k r : ℕ} {i : Fin (r + 1)}
private theorem sup_single_of_inV (p q : Fin (2 * r + k + 1)) (hp : Qx2.inV k r i p) (hq : Qx2.inV k r i q) :
    Sup k r i (Matrix.single p q (1 : ℂ)) := by
  have hi := i.isLt
  have hcol : ∀ (M : Mx k r) (x y : Fin (2 * r + k + 1)), (M *ᵥ bvec x) y = M y x := by
    intro M x y
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hz : ∀ x y : Fin (2 * r + k + 1), Qx2.inV k r i x → ¬ Qx2.inV k r i y → Hpk k r x y = 0 := by
    intro x y hx hy
    have hne : x ≠ y := by rintro rfl; exact hy hx
    simp only [Qx2.inV] at hx hy
    simp only [Hpk, hne, and_false, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega)]
  intro x hx
  have hne : q ≠ x := by rintro rfl; exact hx hq
  refine ⟨?_, ?_⟩
  · ext y
    rw [hcol]
    simp [Matrix.single_apply, hne]
  · ext y
    rw [hcol, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz' : z = p
    · subst hz'
      rw [hz _ _ hp hx, mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro w _
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, Ne.symm hz']
end Sup
section Lin
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Lin
end CapelliCoordinates
namespace CapelliCoordinates
section Cap
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Cap
end CapelliCoordinates
namespace CapelliCoordinates
section Frame
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
private theorem operator_rep_smul {i : Fin (r + 1)} {X : Module.End ℂ (SV k r i D E)}
    {T : (Mx k r → E) → Mx k r → E} (h : OperatorRepresentations.Rep X T) (c : ℂ) :
    OperatorRepresentations.Rep (c • X) (fun f x => c • T f x) :=
  ⟨h.1.smul c, fun φ g hg => by simp [h.2 φ g hg]⟩
end Frame
end CapelliCoordinates
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliCoordinates
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.CapelliCoordinates
theorem _root_.solution (hD : IsOpen D) {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (hB : ∀ a, inWb k r (Bs a))
    (P Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ)
    (ι : Fin m → Fin (mdim k r (Fin.last r)))
    (hP : ∀ a c, P c (ι a) = Bs a (posL k r (Fin.last r) c))
    (hQ : ∀ b d, Q (ι b) d = herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (Bs b)) (a b : Fin m) :
    OperatorRepresentations.Rep (Econj (EV k r (Fin.last r) D E) P Q (ι a) (ι b))
      (fun f => RZ (Hpk k r) (unitB (Hpk k r) Bs a b) f) := by
  have hin : ∀ c : Fin (mdim k r (Fin.last r)), Qx2.inV k r (Fin.last r) (posL k r (Fin.last r) c) := by
    intro c
    have hc := c.isLt
    simp only [Qx2.inV, posL, mdim, Fin.val_last] at hc ⊢
    omega
  have hS : ∀ c d, Sup k r (Fin.last r)
      (Matrix.single (posL k r (Fin.last r) c) (posL k r (Fin.last r) d) (1 : ℂ)) :=
    fun c d => sup_single_of_inV _ _ (hin c) (hin d)
  have hGs : ∀ c d, Qx2.Good k r (Fin.last r) D
      (fun f : Mx k r → E => EH k r (posL k r (Fin.last r) c) (posL k r (Fin.last r) d) f) := by
    intro c d
    obtain ⟨h1, h2⟩ := (hS c d).lie
    exact good_rz hD h1 h2
  have hSu : Sup k r (Fin.last r) (unitB (Hpk k r) Bs a b) := by
    rw [unitB_expand Bs hB a b]
    exact sup_sum _ _ fun c _ => sup_sum _ _ fun d _ => (hS c d).smul _
  obtain ⟨hu1, hu2⟩ := hSu.lie
  have hrep : OperatorRepresentations.Rep (Econj (EV k r (Fin.last r) D E) P Q (ι a) (ι b))
      (fun f x => ∑ c, ∑ d, (P c (ι a) * Q (ι b) d) •
        EH k r (posL k r (Fin.last r) c) (posL k r (Fin.last r) d) f x) := by
    unfold Econj
    exact OperatorRepresentations.rep_sum _ _ _ fun c _ => OperatorRepresentations.rep_sum _ _ _ fun d _ =>
      operator_rep_smul (OperatorRepresentations.rep_opV hD (hGs c d)) _
  refine ⟨good_rz hD hu1 hu2, fun φ g hg => ?_⟩
  rw [hrep.2 φ g hg]
  obtain ⟨L, hL⟩ := rz_linear φ.2.1 hg
  show _ = RZ (Hpk k r) (unitB (Hpk k r) Bs a b) φ.1 g
  rw [hL _ hSu, unitB_expand Bs hB a b, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, ← hL _ (hS c d), hP, hQ]
  rfl
end Formalism.FourierDecayAlt.P.CapelliCoordinates
