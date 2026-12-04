-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.pullNC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:57:44.824816+00:00
-- url     : https://prove2.me/submissions/8e4fe0e3-cf34-4f22-abcb-e7a017048849

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
theorem _root_.solution (G : C ⥤ ModuleCat.{0} R) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (f : NC G m)
    (c : Fin (n + 1) ⥤ C) :
    pullNC G θ f c = (G.map (c.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom (f (θ.monotone.functor ⋙ c)) :=
  rfl
end GlobalTheory.CompanionTheory.Hodge.Nerve
