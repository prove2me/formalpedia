-- Prove2me | solution 1 for GlobalTheory.EllipticCM.exists_isAnalyticIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:31:08.213467+00:00
-- url     : https://prove2.me/submissions/9d4b02dc-d0cd-4be6-bcf0-84051068cb71

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_f5.hex_a8.Thm_GlobalTheory_eventually_notMem_periodLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {X : WeierstrassCurve ℂ} {Λ : AddSubgroup ℂ} {L : PeriodPair} {C : VariableChange ℂ}
namespace GlobalTheory.EllipticCM
theorem _root_.solution (h : C • X = latticeCurve L) {α : ℂ} (hα : α ≠ 0)
    (hΛ : ∀ z, z ∈ Λ ↔ α * z ∈ L.lattice) :
    ∃ ξ : (ℂ ⧸ Λ) ≃+ X.toAffine.Point, IsAnalyticIso ξ ∧
      ∀ z : ℂ, ξ z = variableChangePoint C h (latticePoint L (α * z)) := by
  let φ : ℂ →+ X.toAffine.Point :=
    (variableChangePoint C h).comp ((latticePointHom L).comp (AddMonoidHom.mulLeft α))
  have hφ : ∀ z, φ z = variableChangePoint C h (latticePoint L (α * z)) := fun _ => rfl
  have hker : Λ = φ.ker := by
    ext z
    rw [AddMonoidHom.mem_ker, hφ, map_eq_zero_iff _ (variableChangePoint_bijective C h).1,
      latticePoint_eq_zero_iff, hΛ]
  have hs : Function.Surjective φ :=
    (variableChangePoint_bijective C h).2.comp
      ((latticePoint_surjective L).comp (mul_left_surjective₀ hα))
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs), fun z hz => ?_, fun z => rfl⟩
  have hz' : α * z ∉ L.lattice := (hΛ z).not.1 hz
  have hP : AnalyticAt ℂ (fun w => L.weierstrassP (α * w)) z :=
    (L.analyticOnNhd_weierstrassP _ hz').comp_of_eq (f := fun w => α * w) (by fun_prop) rfl
  have hP' : AnalyticAt ℂ (fun w => L.derivWeierstrassP (α * w)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ hz').comp_of_eq (f := fun w => α * w) (by fun_prop) rfl
  refine ⟨fun w => (C.u : ℂ) ^ 2 * L.weierstrassP (α * w) + C.r,
    fun w => (C.u : ℂ) ^ 3 * (L.derivWeierstrassP (α * w) / 2) +
      (C.u : ℂ) ^ 2 * C.s * L.weierstrassP (α * w) + C.t, by fun_prop, by fun_prop, ?_⟩
  filter_upwards [(continuous_const_mul α).continuousAt.eventually
    (eventually_notMem_periodLattice L hz')] with w hw
  change ∃ h, φ w = _
  rw [hφ, latticePoint_of_notMem L hw, variableChangePoint_some]
  exact ⟨_, rfl⟩
end GlobalTheory.EllipticCM
