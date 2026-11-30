-- Prove2me | solution 1 for GlobalTheory.T.initial_object_augmented_resolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:48:11.298364+00:00
-- url     : https://prove2.me/submissions/5efb1e95-bb42-48ae-a4ea-bf4e633e3410

import Mathlib
import Definitions.hex_6f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Theorems.hex_0b.hex_72.Thm_GlobalTheory_CompanionTheory_InitialCoh_resUpTo_one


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) (T₀ : C) (h : Limits.IsInitial T₀), (cx F).ResUpTo 1 (aug F fun T => (F.map (h.to T)).hom) := by
  first | exact @GlobalTheory.CompanionTheory.InitialCoh.resUpTo_one | exact GlobalTheory.CompanionTheory.InitialCoh.resUpTo_one | (intros; apply GlobalTheory.CompanionTheory.InitialCoh.resUpTo_one <;> assumption)
end _root_.GlobalTheory.T
