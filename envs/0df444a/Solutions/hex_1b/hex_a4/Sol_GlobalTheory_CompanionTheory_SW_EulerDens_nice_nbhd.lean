-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerDens.nice_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:52:57.851129+00:00
-- url     : https://prove2.me/submissions/1816ba64-f165-4dd9-88eb-77496da92279

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCf
namespace GlobalTheory.CompanionTheory.SW.EulerDens
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {lam : Measure (Fv F v)} (h : IsStdV v lam)
    {s : Fv F v} {n : Set (Fv F v)} (hn : n ∈ 𝓝 s) :
    ∃ V : Set (Fv F v), IsOpen V ∧ V ⊆ n ∧ 0 < lam V ∧ lam V < ⊤ := by
  haveI := h.1
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds hn
  refine ⟨interior K, isOpen_interior, interior_subset.trans hKn, ?_, ?_⟩
  · exact isOpen_interior.measure_pos lam ⟨s, mem_interior_iff_mem_nhds.2 hK⟩
  · exact (measure_mono interior_subset).trans_lt hKc.measure_lt_top
end GlobalTheory.CompanionTheory.SW.EulerDens
