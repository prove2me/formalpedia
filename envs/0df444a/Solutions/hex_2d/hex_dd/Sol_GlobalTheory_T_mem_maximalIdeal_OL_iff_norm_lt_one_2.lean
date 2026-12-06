-- Prove2me | solution 2 for GlobalTheory.T.mem_maximalIdeal_OL_iff_norm_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:25.036579+00:00
-- url     : https://prove2.me/submissions/945c572a-60c1-4508-a9c3-8f86ccfc488f

import Mathlib
import Definitions.hex_6c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOne
import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_d3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOneStatement
import Theorems.hex_8d.hex_ba.Thm_GlobalTheory_IntMaxFinExt_mem_maximalIdeal_iff_norm_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : Loc.FinExt l) [IsLocalRing ↥(Loc.OL K)] (y : ↥(Loc.OL K)), y ∈ IsLocalRing.maximalIdeal ↥(Loc.OL K) ↔ ‖((y : ↥K.1) : PadicAlgCl l)‖ < 1 := by
  first | exact @GlobalTheory.IntMaxFinExt.mem_maximalIdeal_iff_norm_lt_one | exact GlobalTheory.IntMaxFinExt.mem_maximalIdeal_iff_norm_lt_one | (intros; apply GlobalTheory.IntMaxFinExt.mem_maximalIdeal_iff_norm_lt_one <;> assumption)
end _root_.GlobalTheory.T
