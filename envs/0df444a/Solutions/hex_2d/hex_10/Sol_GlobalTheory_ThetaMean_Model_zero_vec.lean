-- Prove2me | solution 1 for GlobalTheory.ThetaMean.Model.zero_vec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:41.838133+00:00
-- url     : https://prove2.me/submissions/47705810-134d-4f63-b822-2ac4fb6c25c9

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero GlobalTheory.ThetaMean
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaMean GlobalTheory.ThetaMean.Model
variable {D : D7}
theorem solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (K : Subgroup (GA D S)) : IsThetaFunO ψ S T 0 ∧ IsKFinVec ω K 0 := by
  refine ⟨⟨fun _ _ => by simp, ⟨⊤, isOpen_univ, fun u _ _ => funext fun w => by simp [heisO]⟩, continuous_const,
    fun _ _ _ _ _ => contDiff_const⟩, ?_⟩
  have : Submodule.span ℂ {f : WO S T → ℂ | ∃ k ∈ K, f = ω (k, 1) 0} = ⊥ :=
    Submodule.span_eq_bot.2 (by rintro _ ⟨k, -, rfl⟩; exact map_zero _)
  rw [IsKFinVec, this]
  infer_instance
