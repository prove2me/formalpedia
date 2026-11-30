-- Prove2me | Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:48:50.673116+00:00
-- url     : https://prove2.me/theorems/f896a223-1c5e-483e-a608-1b479042cc0c
-- title:
--   Adelic Lattice Self Dual Hermitian
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Self Dual Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeSelfDualHermitian.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
namespace GlobalTheory.AdelicLattice
end GlobalTheory.AdelicLattice


