-- Prove2me | solution 1 for GlobalTheory.LocGL.IrrGL.isCusp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:15.244084+00:00
-- url     : https://prove2.me/submissions/a02784a7-7519-44ba-ac17-91806d62342e

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
open GlobalTheory.LocGL.IrrGL
namespace GlobalTheory.LocGL.IrrGL
theorem _root_.solution {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V} {hs : IsSmooth π} {hi : π.IsIrreducible} :
    (of π hs hi).IsCusp ↔ 0 < N ∧ IsCuspidal π := by
  show 0 < N ∧ IsCuspidal (of π hs hi).rep ↔ _
  exact and_congr Iff.rfl ⟨fun h => isCuspidal_of_equiv (equivOf π hs hi).symm h,
    fun h => isCuspidal_of_equiv (equivOf π hs hi) h⟩
end GlobalTheory.LocGL.IrrGL
