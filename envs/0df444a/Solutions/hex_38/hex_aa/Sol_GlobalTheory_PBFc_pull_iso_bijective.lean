-- Prove2me | solution 1 for GlobalTheory.PBFc.pull_iso_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T01:29:36.316918+00:00
-- url     : https://prove2.me/submissions/62b1ddd8-2306-4007-9ee3-612964faa457

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_03.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRuleStatement
import Definitions.hex_13.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductVanishingAboveDegree
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainProductAlexanderWhitneyFormula
import Definitions.hex_fa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleClassesPullbackCup
import Definitions.hex_b6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCocycleSimplicialLevelsCup
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.PBFc
open GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ
variable (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc}
  (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B) (i : ℤ)
namespace GlobalTheory.PBFc
theorem _root_.solution {E E' : Spc} (e : E ≅ E') (F : Shv (ZMod q)) (n : ℤ) :
    Function.Bijective (pull (ZMod q) e.hom F n) := by
  refine ⟨fun x y hxy => ?_, fun y => ⟨pull (ZMod q) e.inv F n y, ?_⟩⟩
  · have hx := (pull_comp (ZMod q) e.inv e.hom F n x).symm
    have hy := (pull_comp (ZMod q) e.inv e.hom F n y).symm
    rw [e.inv_hom_id, pull_id] at hx hy
    exact hx.symm.trans ((congrArg _ hxy).trans hy)
  · rw [← pull_comp, e.hom_inv_id, pull_id]
end GlobalTheory.PBFc
