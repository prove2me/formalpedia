-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KOneReps.exists_of_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:24.214747+00:00
-- url     : https://prove2.me/submissions/52e477c6-7c1c-4c09-b9a6-759c0ce03e6f

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
import Definitions.hex_55.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepresentativesForAdmissibleData
import Theorems.hex_a8.hex_b8.Thm_GlobalTheory_CompanionTheory_KOneReps_count_Idl
import Theorems.hex_1c.hex_35.Thm_GlobalTheory_CompanionTheory_KOneReps_absNorm_Idl
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f2.hex_3b.Thm_GlobalTheory_NumeratorIdeal_valuation_eq_count
import Theorems.hex_eb.hex_c1.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_mk_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneReps
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
variable {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.KOneReps
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K) (M : ∀ v : Pl, LM c v)
    (hM : ∀ v, (M v).ok) (d : Pl →₀ ℤ) (hd : d ∈ Tm M) (h : ClassGroup.mk K (Idl M d) = 1) :
    ∃ κ ∈ K1 K, d = vK M κ := by
  obtain ⟨β, hβ⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 h)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hβ
    exact (Idl M d).ne_zero hβ
  have hN : Algebra.norm ℚ β = 1 := by
    have h1 := absNorm_Idl h2 M d
    rw [hβ, FractionalIdeal.absNorm_span_singleton (𝓞 K)] at h1
    have h3 := GroundTheory.Heights₂.Theta.algebraNorm_pos hβ0
    rwa [abs_of_pos h3] at h1
  refine ⟨Units.mk0 β hβ0, ?_, ?_⟩
  · rw [K1, MonoidHom.mem_ker]
    exact Units.ext hN
  · ext v
    rw [vK_apply h2 M hM]
    by_cases hs : (M v).IsSp
    · rw [order_unit_split_datum_valuation h2 _ (hM v) hs, Units.val_mk0, GlobalTheory.NumeratorIdeal.valuation_eq_count K _ hβ0,
        WithZero.log_exp, neg_neg, ← hβ, count_Idl M hM v hs]
    · rw [order_unit_field_datum_zero _ hs]
      by_contra h0
      exact hs (hd v h0)
end GlobalTheory.CompanionTheory.KOneReps
