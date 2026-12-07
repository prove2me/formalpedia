-- Prove2me | Definitions.hex_80.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaSplitHalfPointMultipliesByCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KappaSplitHalfPointMultipliesByCharacter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:18:37.642548+00:00
-- url     : https://prove2.me/theorems/80432d2d-c5ab-51be-8d44-b3041a484ef7
-- title:
--   Kappa Split Half Point Multiplies By Character
-- statement:
--   Definitions and structural lemmas for Kappa Split Half Point Multiplies By Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KappaSplitHalfPointMultipliesByCharacter.lean

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualPickDot
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.KappaRowChar
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.KappaRowChar
end
namespace GlobalTheory.KappaRowChar
open GlobalTheory.FinPl.LineAct (iota)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.KappaRowChar
namespace GlobalTheory.KappaRowChar
open GlobalTheory.FinPl.LineAct (iota)
end GlobalTheory.KappaRowChar


