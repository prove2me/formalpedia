-- Prove2me | Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:15:55.469645+00:00
-- url     : https://prove2.me/theorems/044281d1-daf8-5ab1-ac00-0bd934632b65
-- title:
--   Exists Rational Dual Complement Sandwich
-- statement:
--   Definitions and structural lemmas for Exists Rational Dual Complement Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PerfectCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D)
def pr {a b : ℕ} (A : Matrix (Fin W.rank) (Fin a) D.host.E) (B : Matrix (Fin b) (Fin V.rank) D.host.E) (x : WO V W) :
    Mx D a b :=
  rat Aᴴ * gA W * x * giA V * rat Bᴴ
end GlobalTheory.PerfectCompl
namespace GlobalTheory.PerfectCompl
open GlobalTheory.MixModel
variable {D : D7}
variable (V W : HSp D)
end GlobalTheory.PerfectCompl


