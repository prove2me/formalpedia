-- Prove2me | Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatementCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatementCharZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:49:17.361896+00:00
-- url     : https://prove2.me/theorems/f3fc4826-2c85-5d9f-93a9-88bfa29248e0
-- title:
--   Stalks Of Ring Statement Char Zero
-- statement:
--   Definitions and structural lemmas for Stalks Of Ring Statement Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StalksOfRingStatementCharZero.lean

import Mathlib
import Definitions.hex_2c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalksOfRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.NormalBaseChange
open scoped TensorProduct
open GlobalTheory.FibreChart
end GlobalTheory.NormalBaseChange


