-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.split_places_weil_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:01:25.775985+00:00
-- url     : https://prove2.me/submissions/1a6e6d61-0ced-4a8b-94e0-75507d942a62

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_d2.hex_fa.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_exists_place
import Theorems.hex_b9.hex_58.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_natCast_mem_iff
import Theorems.hex_9c.hex_ee.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_mem_range_resW_iff
import Theorems.hex_93.hex_b7.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_isSplitAt_of
import Theorems.hex_d7.hex_d1.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_natCast_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open SplitPlaceExtension
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : ContinuousInvariantCoefficients := by
  intro E Ω _ _ _ _ _ _ A w h X
  obtain ⟨w', h'⟩ := exists_place (M := X.M) h
  exact ⟨w', h', isSplitAt_of h h', natCast_mem_iff h h', mem_range_resW_iff h h'⟩
end PositivityTheory.Pf1.CLGD.K
