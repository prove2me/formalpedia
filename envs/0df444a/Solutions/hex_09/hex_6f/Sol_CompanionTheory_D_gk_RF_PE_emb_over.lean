-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.emb_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:28.411946+00:00
-- url     : https://prove2.me/submissions/7519176d-8a29-4ed3-97a3-d6156f886d6c

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution (p : InfinitePlace I.F × Bool) (a : I.F) : emb I p (algebraMap I.F I.E a) = p.1.embedding a := by
  have := I.cm.totReal
  obtain ⟨v, b⟩ := p
  cases b
  · exact I.φ_over v a
  · show conj (I.φ v _) = _
    rw [I.φ_over]
    exact RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal v.embedding) a
end CompanionTheory.D.gk.RF.PE
