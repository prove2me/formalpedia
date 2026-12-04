-- Prove2me | solution 1 for GlobalTheory.IntOfFinExt.toIntOf_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:24.70549+00:00
-- url     : https://prove2.me/submissions/6e313519-2e80-49c5-9a94-fc17e4d69090

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_13.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOf
import Theorems.hex_78.hex_4e.Thm_GlobalTheory_IntNormFinExt_mem_OL_iff_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.IntOfFinExt
namespace GlobalTheory.IntOfFinExt
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K : Loc.FinExt l) :
    Function.Bijective (toIntOf l K) := by
  constructor
  · intro a b h
    have h' : (((a : ↥K.1) : PadicAlgCl l)) = ((b : ↥K.1) : PadicAlgCl l) :=
      congrArg (fun w : ↥(intOf l K.1) => (w : PadicAlgCl l)) h
    exact Subtype.ext (Subtype.ext h')
  · intro z
    obtain ⟨hK, hn⟩ := (mem_intOf_iff l K.1 z).1 z.2
    refine ⟨⟨⟨(z : PadicAlgCl l), hK⟩,
      (GlobalTheory.IntNormFinExt.mem_OL_iff_norm_le_one l K ⟨(z : PadicAlgCl l), hK⟩).2 hn⟩, ?_⟩
    exact Subtype.ext rfl
end GlobalTheory.IntOfFinExt
