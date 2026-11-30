-- Prove2me | Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
-- name    : Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T21:05:50.955606+00:00
-- url     : https://prove2.me/theorems/779f7b2b-ca4d-49b7-a8bb-2be0ec3d5c70
-- title:
--   Rerealize
-- statement:
--   Definitions and structural lemmas for Rerealize, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Rerealize.lean

import Definitions.hex_a4.hex_26.Def_Formalism_HarderNarasimhan_QuotRealize
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_af.hex_15.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ExistsSmulMemOfFinrankEq
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_57.hex_b7.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ShiftInvariance
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
namespace Formalism.HN
namespace Rerealization
section Lat
variable {G E F : Type*} [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
end Lat
section Abs
variable {R V E E₂ : Type*} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
end Abs
end Rerealization
end Formalism.HN


