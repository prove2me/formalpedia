-- Prove2me | solution 1 for PositivityTheory.ThKW.Eta.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:27:06.265039+00:00
-- url     : https://prove2.me/submissions/986f65f7-c2a8-4b02-8313-8d087a11ebca

import Mathlib
import Definitions.hex_17.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_EtaDef
import Definitions.hex_72.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacte
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceKernelIdeleCharacterTrivialAtInf
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_24.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldCompletionTensorOfIsInertAtStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInertStatement
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_20.hex_ad.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MemSEOfFin
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_CuspRep_eq_one_of_pow_near
import Theorems.hex_ae.hex_c8.Thm_PositivityTheory_ThKW_Eta_small
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
namespace GlobalTheory.HeckeExtend
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.HeckeExtend
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Formalism.IndefR.LiftF
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf GlobalTheory.SplitDetCharF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Eta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (η : (AF F ⊗[F] E)ˣ →* Circle) (hη : Continuous η) :
    ∃ N : ℕ, 0 < N ∧ ∀ w ∈ WE F E N, w ∈ GF F E → η w = 1 := by
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hV : {u | ‖((η u : Circle) : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 (1 : (AF F ⊗[F] E)ˣ) := by
    refine (isOpen_lt (((continuous_subtype_val.comp hη).sub continuous_const).norm) continuous_const).mem_nhds ?_
    show ‖((η 1 : Circle) : ℂ) - 1‖ < 1 / 2
    simp
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨T, hT, hTV⟩ := hV
  obtain ⟨T1, hT1, T2, hT2, hTT⟩ := mem_nhds_prod_iff.1 hT
  have hf : Continuous fun b : AF F ⊗[F] E => 1 + b := by
    first
      | fun_prop
      | exact continuous_add_left 1
      | exact continuous_const_add 1
  have h1 : (fun b : AF F ⊗[F] E => 1 + b) ⁻¹' T1 ∈ 𝓝 0 :=
    hf.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hT1)
  have h2 : (fun b : AF F ⊗[F] E => MulOpposite.op (1 + b)) ⁻¹' T2 ∈ 𝓝 0 :=
    (MulOpposite.continuous_op.comp hf).continuousAt.preimage_mem_nhds
      (by rw [Function.comp_apply, add_zero]; exact hT2)
  obtain ⟨N, hN, hNW⟩ := small _ (Filter.inter_mem h1 h2)
  have key : ∀ z : AF F ⊗[F] E, z - 1 ∈ CE F E N → (1 - fI F E) * z = 1 - fI F E →
      z ∈ T1 ∧ MulOpposite.op z ∈ T2 := by
    intro z hz hz'
    obtain ⟨s, hs, e⟩ := mem_CE.1 hz
    have e2 : 1 + N • (fI F E * s) = z := by
      rw [← mul_smul_comm, e]
      linear_combination -hz'
    have := hNW s hs
    rw [← e2]
    exact this
  refine ⟨N, hN, fun w hw hg => Subtype.ext (GlobalTheory.CuspRep.eq_one_of_pow_near fun n => ?_)⟩
  have a1 := pow_mem hw n
  have a2 := pow_mem hg n
  have := hTV (a := w ^ n) (hTT ⟨(key _ a1.1 a2).1, (key _ a1.2 (inv_mem a2)).2⟩)
  simpa using this
