-- Prove2me | Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivationExtendsCompletedToricChartRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivationExtendsCompletedToricChartRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:33:43.148563+00:00
-- url     : https://prove2.me/theorems/5b5eedd1-5c48-57a0-a11c-d00d7c0a1a11
-- title:
--   Log Derivation Extends Completed Toric Chart Ring
-- statement:
--   Definitions and structural lemmas for Log Derivation Extends Completed Toric Chart Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogDerivationExtendsCompletedToricChartRing.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_cc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendStalkOfIsoStatement
import Definitions.hex_1b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkIdealVanishingIdealPreimageIsoStatement
import Definitions.hex_e6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtensionCompletedEtaleChartStatement
import Definitions.hex_f2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricChartDerivationBoundaryParamMemSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartDer
end GlobalTheory.ChartDer


