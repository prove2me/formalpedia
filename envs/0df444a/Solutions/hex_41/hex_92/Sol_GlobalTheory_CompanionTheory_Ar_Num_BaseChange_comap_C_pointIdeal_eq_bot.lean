-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.comap_C_pointIdeal_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:36.161674+00:00
-- url     : https://prove2.me/submissions/795b2dcc-cf13-4521-a711-cf1f6c0a0389

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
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
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O']
  [Algebra O O'] [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω']
  [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {K : Type} {J : K → Type} (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution (hinj : Function.Injective (algebraMap O' Ω')) :
    (pointIdeal O' (fun v => algebraMap Ω Ω' (y v))).comap
      (C : O' →+* MvPolynomial (Σ k, J k) O') = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have h0 : pointConeMap O' (fun v => algebraMap Ω Ω' (y v))
      (C a : MvPolynomial (Σ k, J k) O') = 0 := ha
  simp only [pointConeMap, aeval_C, MvPolynomial.algebraMap_eq] at h0
  have h1 : algebraMap O' Ω' a = 0 := by
    simpa using h0
  exact (Submodule.mem_bot _).2 (hinj (by rw [h1, map_zero]))
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
