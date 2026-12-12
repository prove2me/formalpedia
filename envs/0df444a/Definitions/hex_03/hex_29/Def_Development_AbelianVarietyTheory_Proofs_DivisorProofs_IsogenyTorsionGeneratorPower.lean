-- Prove2me | Definitions.hex_03.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyTorsionGeneratorPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyTorsionGeneratorPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:24:59.475627+00:00
-- url     : https://prove2.me/theorems/0329342a-88d3-59e8-a5b8-7161c5459ac0
-- title:
--   Isogeny Torsion Generator Power
-- statement:
--   Definitions and structural lemmas for Isogeny Torsion Generator Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyTorsionGeneratorPower.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIsoOfSurjectivePrincipalPairing
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsGenThetaOfIsAbelianScheme
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KillSquare
open GlobalTheory.CechPic
section SlopeTestRemainingChoices
open GlobalTheory GlobalTheory.CM GlobalTheory.KerPow GlobalTheory.CM.PairingIso
end SlopeTestRemainingChoices
end GlobalTheory.KillSquare
namespace GlobalTheory.KillSquare
open GlobalTheory.CechPic
end GlobalTheory.KillSquare


