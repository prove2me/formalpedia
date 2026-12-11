-- Prove2me | Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainChartFramesBadPrimeCongruentOneOfAdelicAgre
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainChartFramesBadPrimeCongruentOneOfAdelicAgre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T21:32:10.881572+00:00
-- url     : https://prove2.me/theorems/d5582e5e-db9d-5d0b-b718-e32b3cd877ea
-- title:
--   Chain Chart Frames Bad Prime Congruent One Of Adelic Agre
-- statement:
--   Definitions and structural lemmas for Chain Chart Frames Bad Prime Congruent One Of Adelic Agre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainChartFramesBadPrimeCongruentOneOfAdelicAgre.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrimeStatement
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrameAway
open NumberField IsDedekindDomain Matrix _root_.Formalism.BasicNotions _root_.Formalism.UG _root_.Formalism.L2.Col GlobalTheory.TwU GlobalTheory.TwU.Model
open scoped TensorProduct
section Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
end Core
section Seam
open _root_.Formalism.L2.Ker _root_.Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X)
end Seam
end GlobalTheory.FrameAway


