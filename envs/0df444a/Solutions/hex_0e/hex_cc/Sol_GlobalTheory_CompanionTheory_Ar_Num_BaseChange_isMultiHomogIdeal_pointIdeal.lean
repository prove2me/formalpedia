-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.isMultiHomogIdeal_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:11:38.984132+00:00
-- url     : https://prove2.me/submissions/436f4b1b-5e0c-48cf-a9be-870e1b87bcfc

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_38.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_map_le_pointIdeal
import Theorems.hex_47.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_exists_decomp_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {O Ω O' Ω' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
  [CharZero Ω] [Algebra O Ω] [CommRing O'] [IsDomain O'] [Algebra O O'] [Algebra.IsAlgebraic O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} {J : K → Type} (y : (Σ k, J k) → Ω)
variable [DecidableEq K]
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution (hcl : IsIntegrallyClosedIn O Ω)
    (hinj : Function.Injective (algebraMap O' Ω')) (hOO' : Function.Injective (algebraMap O O'))
    (hP : IsMultiHomogIdeal (pointIdeal O y)) :
    IsMultiHomogIdeal (pointIdeal O' (fun v => algebraMap Ω Ω' (y v))) := by
  classical
  intro f hf b
  obtain ⟨r, e, g, hg, rfl⟩ := exists_decomp_mem y hcl hinj hOO' hf
  have hcomp : weightedHomogeneousComponent (blockWeight J) b
      (∑ i, C (e i) * MvPolynomial.map (algebraMap O O') (g i)) =
      ∑ i, C (e i) * MvPolynomial.map (algebraMap O O')
        (weightedHomogeneousComponent (blockWeight J) b (g i)) := by
    ext m
    simp only [coeff_weightedHomogeneousComponent, coeff_sum, coeff_C_mul, coeff_map]
    split_ifs <;> simp
  rw [hcomp]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
    (map_le_pointIdeal y (Ideal.mem_map_of_mem _ (hP _ (hg i) b)))
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
