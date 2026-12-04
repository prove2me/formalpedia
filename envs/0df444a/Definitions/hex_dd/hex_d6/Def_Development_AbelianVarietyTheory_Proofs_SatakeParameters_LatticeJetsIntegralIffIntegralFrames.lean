-- Prove2me | Definitions.hex_dd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFrames
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFrames
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:11:00.86917+00:00
-- url     : https://prove2.me/theorems/ddd6b2c1-6a9d-5842-9e6a-fc6efa9598ad
-- title:
--   Lattice Jets Integral Iff Integral Frames
-- statement:
--   Definitions and structural lemmas for Lattice Jets Integral Iff Integral Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
namespace GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames
open MvPowerSeries GlobalTheory.Proof.DirectionalDerivative
section Formal
variable {p : ℕ} [Fact p.Prime] {σ κ : Type}
end Formal
end GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames


