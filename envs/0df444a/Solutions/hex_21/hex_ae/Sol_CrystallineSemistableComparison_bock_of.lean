-- Prove2me | solution 1 for CrystallineSemistableComparison.bock_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:41.013956+00:00
-- url     : https://prove2.me/submissions/a8746b73-7210-45c6-b930-23fb83289eca

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_d6.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BockOf
import Theorems.hex_8f.hex_cf.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_comp
import Theorems.hex_3b.hex_b9.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_nsmul
import Theorems.hex_20.hex_6d.Thm_CrystallineSemistableComparison_PostcompositionHomotopy_post_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
namespace CrystallineSemistableComparison
theorem _root_.solution (hS : InTwSeq) (hR : InRedSh) : BocksteinInputFromFormal := by
  intro hF p a b _ X _ n i z hz
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ hp⟩
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp⟩
  obtain ⟨π, π', l, hπ, hπ', hepi, htor, hcomp⟩ := hS p a b i
  have hex : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  obtain ⟨c, hc⟩ := hF.a7 (ZMod (p ^ (a + b))) _ hex
  have e1 := hR _ _ (dvdB p a b) i π hπ (sch.obj X) n z
  rw [hz, map_zero] at e1
  obtain ⟨w', hw'⟩ := ((hc ((chains (ZMod (p ^ (a + b)))).obj (sch.obj X)) n).1 z).1 e1.symm
  subst hw'
  refine ⟨?_, ?_⟩
  · change p ^ a • HK.post _ _ (kernel.ι π) n w' = 0
    rw [← PostcompositionHomotopy.post_nsmul, htor, PostcompositionHomotopy.post_zero]
  · have hA := hF.a8 _ _ (ZMod.castHom (dvdA p a b) (ZMod (p ^ a))) (sch.obj X) (tw (p ^ a) i) n
    obtain ⟨v, hv⟩ := hA.2 (HK.post _ _ l n w')
    refine ⟨v, hA.1 ?_⟩
    rw [hR _ _ (dvdA p a b) i π' hπ' (sch.obj X) n, map_nsmul, hv]
    change HK.post _ _ π' n (HK.post _ _ (kernel.ι π) n w') = _
    rw [← PostcompositionHomotopy.post_comp, hcomp, PostcompositionHomotopy.post_nsmul]
end CrystallineSemistableComparison
