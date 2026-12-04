-- Prove2me | Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
-- name    : Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:29:44.428257+00:00
-- url     : https://prove2.me/theorems/c8454f05-2d30-52b1-82ce-0436c35ace6d
-- title:
--   Cartan A
-- statement:
--   Definitions and structural lemmas for Cartan A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
namespace PositivityTheory.ThKF.Cart
section Frame
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
end Frame
section Adele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def ofInf (c : ∀ w : InfinitePlace F, w.Completion) : AF F := ((c : Ainf F), (0 : Af F))
variable {β : Type} [Fintype β] [DecidableEq β]
end Adele
end PositivityTheory.ThKF.Cart
end


