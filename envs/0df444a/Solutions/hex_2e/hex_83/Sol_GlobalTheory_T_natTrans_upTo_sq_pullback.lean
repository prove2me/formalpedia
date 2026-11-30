-- Prove2me | solution 1 for GlobalTheory.T.natTrans_upTo_sq_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:38.257733+00:00
-- url     : https://prove2.me/submissions/2d045536-69a1-401c-8936-660245eb8890

import Mathlib
import Definitions.hex_af.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullback
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Theorems.hex_a3.hex_7b.Thm_GlobalTheory_CompanionTheory_CoefUpTo_coef_upTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F F' : C ⥤ ModuleCat.{w} R} (α : F ⟶ F') (s : R), (∀ T, UpTo s (α.app T).hom) → ∀ n, UpTo (s ^ 2) ((Mor.ofNatTrans α).pull n) := by
  first | exact @GlobalTheory.CompanionTheory.CoefUpTo.coef_upTo | exact GlobalTheory.CompanionTheory.CoefUpTo.coef_upTo | (intros; apply GlobalTheory.CompanionTheory.CoefUpTo.coef_upTo <;> assumption)
end _root_.GlobalTheory.T
