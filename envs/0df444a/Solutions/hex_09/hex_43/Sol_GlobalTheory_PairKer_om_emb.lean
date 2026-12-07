-- Prove2me | solution 1 for GlobalTheory.PairKer.om_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:34:15.796343+00:00
-- url     : https://prove2.me/submissions/0a85a3b8-d9aa-40be-b275-b2f030f353a4

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_c8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarian
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_MixModel_OrthDec_emb_jB
import Theorems.hex_9a.hex_e6.Thm_GlobalTheory_MixModel_OrthDec_emb_mem_GQ
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_5a.hex_b5.Thm_GlobalTheory_T_weilRepresentation_rational_translate_substitution
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.PairKer
variable {D : D7}
namespace GlobalTheory.PairKer
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T A L : HSp D} {χ χ' : (AE D)ˣ →* Circle} {om : Om S T}
    (h : IsWeilDatumO ψ S T χ χ' om) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (o : OrthDec T A L) {γ : GA D A}
    (hγ : γ ∈ GQ A) (h₀ : GA D S) (h₁ : GA D A) (w : WO S L) :
    om (h₀, o.emb (γ * h₁, 1)) f (o.jB ⬝ w) = om (h₀, o.emb (h₁, 1)) f (o.jB ⬝ w) := by
  have hg : o.emb (γ, 1) ∈ GQ T := o.emb_mem_GQ hγ (GQ L).one_mem
  have a1 : o.emb (γ, 1) * o.emb (h₁, 1) = o.emb (γ * h₁, 1) := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have a2 : (o.emb (γ, 1))⁻¹ = o.emb (γ⁻¹, 1) := by
    rw [← map_inv]; exact congrArg _ (Prod.ext rfl inv_one)
  have a3 : mt T (o.emb (γ⁻¹, 1)) ⬝ (o.jB ⬝ w) = o.jB ⬝ w := by
    rw [cancel₂ (o.emb_jB _ _), mt_one, Matrix.mul_one]
  have key : ∀ (δ : GA D T) (x : WO S T), δ ∈ GQ T → mt T δ⁻¹ ⬝ x = x → ∀ k, om (h₀, δ * k) f x = om (h₀, k) f x := by
    intro δ x hδ hx k
    have e := GlobalTheory.T.weilRepresentation_rational_translate_substitution D ψ S T _ _ _ h f hf 1 (GQ S).one_mem δ hδ h₀ k x
    rwa [one_mul h₀, hx, mt_one, Matrix.mul_one] at e
  rw [← a1]
  exact key _ _ hg (by rw [a2]; exact a3) _
end GlobalTheory.PairKer
