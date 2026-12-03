-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.th_Ip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:06:56.622184+00:00
-- url     : https://prove2.me/submissions/2cb40fad-4d55-498f-a64b-38145035378a

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_39.hex_3d.Thm_UpperTheory_V_Pr_Thick_charpoly_th
import Theorems.hex_33.hex_a3.Thm_UpperTheory_V_Pr_Thick_chi_res
import Theorems.hex_23.hex_0f.Thm_UpperTheory_V_Pr_Thick_charpoly_star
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
theorem _root_.solution {u : G.St} {g : G.G₀} (hg : g ∈ r.Ip u) {f : B.B →+* Q}
    (hf : ∀ a ∈ maximalIdeal B.B, f a ∈ maximalIdeal Q) {σ : G.G₀ →* Matrix (Fin n) (Fin n) Q}
    (h : B.u.D.map f = GDet.ofRep σ) {m : ℕ} (hm : IsUnit (m : Q)) (y : MonoidAlgebra B.B G.G₀)
    (hy : y = MonoidAlgebra.single g 1 ∨ y = G.star O B.B n (MonoidAlgebra.single g 1)) (h1 : th f σ y ^ m = 1) :
    th f σ (y - 1) = 0 := by
  have hchar : (th f σ y).charpoly.map (residue Q) = (X - 1) ^ n := by
    rcases hy with rfl | rfl
    · rw [charpoly_th h]
      exact chi_res B hg f hf
    · rw [charpoly_star B h, charpoly_th h]
      exact chi_res B hg f hf
  rw [map_sub, map_one]
  set M := th f σ y with hM
  set π := residue Q
  set x := π.mapMatrix M with hx
  have hnil : IsNilpotent (x - 1) := by
    refine ⟨n, ?_⟩
    have := Matrix.aeval_self_charpoly x
    rw [hx, RingHom.mapMatrix_apply, Matrix.charpoly_map, hchar] at this
    simpa [hx, RingHom.mapMatrix_apply] using this
  set p : Polynomial (ResidueField Q) := ∑ i ∈ Finset.range m, X ^ i
  have hroot : (p - C (p.eval 1)).IsRoot 1 := by simp
  have hq := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := p - C (p.eval 1)) (a := 1)).mpr hroot
  have hsum : π.mapMatrix (∑ i ∈ Finset.range m, M ^ i) =
      algebraMap (ResidueField Q) _ (p.eval 1) + (x - 1) * aeval x ((p - C (p.eval 1)) /ₘ (X - C 1)) := by
    have e := congrArg (aeval x) hq
    rw [map_mul, map_sub, aeval_C, aeval_X, map_one] at e
    rw [e, map_sub, aeval_C, add_sub_cancel, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow, aeval_X_pow]
  have hunit : IsUnit (∑ i ∈ Finset.range m, M ^ i) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    refine ((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero
    rw [hsum]
    refine IsNilpotent.isUnit_add_left_of_commute ?_ ?_ ?_
    · refine Commute.isNilpotent_mul_right ?_ hnil
      have hc := (Commute.all (X - C 1 : Polynomial (ResidueField Q))
        ((p - C (p.eval 1)) /ₘ (X - C 1))).map (aeval x)
      simpa using hc
    · have : p.eval 1 = (m : ResidueField Q) := by simp [p]
      rw [this]
      have hmu : IsUnit (π (m : Q)) := hm.map π
      rw [map_natCast] at hmu
      exact hmu.map _
    · exact (Algebra.commute_algebraMap_left _ _).symm
  have hs : (M - 1) * ∑ i ∈ Finset.range m, M ^ i = 0 := by
    rw [mul_geom_sum, h1, sub_self]
  exact (hunit.mul_left_eq_zero).mp hs
end UpperTheory.V.Pr.Thick
