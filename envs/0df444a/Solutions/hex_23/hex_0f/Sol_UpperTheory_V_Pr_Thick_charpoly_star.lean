-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.charpoly_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:05:32.860158+00:00
-- url     : https://prove2.me/submissions/013d13d7-f1d5-464e-b55a-c3158ad29538

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_39.hex_3d.Thm_UpperTheory_V_Pr_Thick_charpoly_th
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {f : B.B →+* Q} {σ : G.G₀ →* Matrix (Fin n) (Fin n) Q} (h : B.u.D.map f = GDet.ofRep σ)
    (g : G.G₀) : (th f σ (G.star O B.B n (MonoidAlgebra.single g 1))).charpoly =
      (th f σ (MonoidAlgebra.single g 1)).charpoly := by
  ext k
  by_cases hk : k ≤ n
  · rw [charpoly_th h, charpoly_th h, coeff_map, coeff_map]
    congr 1
    have hP := B.u.P (n - k) g
    simp only [GDet.lam, Nat.sub_sub_self hk] at hP
    have := congrArg (fun t => (-1 : B.B) ^ (n - k) * t) hP
    simpa [← mul_assoc, ← mul_pow] using this
  · push_neg at hk
    have hd : ∀ M : Matrix (Fin n) (Fin n) Q, M.charpoly.coeff k = 0 := by
      intro M
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hk
    rw [hd, hd]
end UpperTheory.V.Pr.Thick
