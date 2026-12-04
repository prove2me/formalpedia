-- Prove2me | Definitions.hex_87.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeConcreteDataEqAdelicSpan
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeConcreteDataEqAdelicSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:56:33.834745+00:00
-- url     : https://prove2.me/theorems/8772fea8-26fe-56f4-9017-acca645c4b96
-- title:
--   Adelic Lattice Concrete Data Eq Adelic Span
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Concrete Data Eq Adelic Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeConcreteDataEqAdelicSpan.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace GlobalTheory.St.G
end GlobalTheory.St.G


