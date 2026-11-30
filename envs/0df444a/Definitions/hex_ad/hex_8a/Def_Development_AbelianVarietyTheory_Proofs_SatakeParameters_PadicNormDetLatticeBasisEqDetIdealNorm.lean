-- Prove2me | Definitions.hex_ad.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormDetLatticeBasisEqDetIdealNorm
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormDetLatticeBasisEqDetIdealNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:41.119307+00:00
-- url     : https://prove2.me/theorems/ad8adce6-86f7-5b82-9e8a-6dec204a8a58
-- title:
--   Padic Norm Det Lattice Basis Eq Det Ideal Norm
-- statement:
--   Definitions and structural lemmas for Padic Norm Det Lattice Basis Eq Det Ideal Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PadicNormDetLatticeBasisEqDetIdealNorm.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DetBasisNorm
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.Host GlobalTheory.KerJ NumberField Classical
end GlobalTheory.DetBasisNorm


