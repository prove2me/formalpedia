-- Prove2me | Definitions.hex_21.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportTorsionLabelsThetaSetupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportTorsionLabelsThetaSetupStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:38:06.189927+00:00
-- url     : https://prove2.me/theorems/2102a77a-91e2-5f45-a7c4-0bb89989ebdd
-- title:
--   Galois Transport Torsion Labels Theta Setup Statement
-- statement:
--   Definitions and structural lemmas for Galois Transport Torsion Labels Theta Setup Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransportTorsionLabelsThetaSetupStatement.lean

import Mathlib
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportTorsionLabelsThetaSetup
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory


