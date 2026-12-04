-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.under_conjSrc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:35.393781+00:00
-- url     : https://prove2.me/submissions/aaaa9faf-96fa-4cd8-871c-a0870f1a791f

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_d7.hex_3b.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_ringOfIntegersComplexConj_algebraMap
import Theorems.hex_00.hex_b7.Thm_PositivityTheory_NCmp_mem_conjSrc_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
namespace PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
theorem _root_.solution {E M : Type} [Field E] [NumberField E] [IsCMField E] [Field M] [NumberField M] [IsCMField M]
    [Algebra E M] (w : HeightOneSpectrum (𝓞 M)) :
    (conjSrc (PositivityTheory.NCmp.cc M) w).under (𝓞 E) = conjSrc (PositivityTheory.NCmp.cc E) (w.under (𝓞 E)) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [PositivityTheory.NCmp.mem_conjSrc_iff, HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, Ideal.mem_under,
    Ideal.mem_under, PositivityTheory.NCmp.mem_conjSrc_iff, ringOfIntegersComplexConj_algebraMap]
end PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
