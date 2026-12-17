-- Prove2me | Definitions.hex_87.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfacePullbackLaw
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfacePullbackLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:59:55.025346+00:00
-- url     : https://prove2.me/theorems/87210c29-6c5f-5173-84aa-9cd21a8568b7
-- title:
--   Projective Surface Pullback Law
-- statement:
--   Definitions and structural lemmas for Projective Surface Pullback Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSurfacePullbackLaw.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverageStatement
import Definitions.hex_a1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwistStatement
import Definitions.hex_20.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIsoStatement
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDegreeOfEulerCharStatement
import Definitions.hex_dd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
namespace GlobalTheory.PullCh
end GlobalTheory.PullCh


