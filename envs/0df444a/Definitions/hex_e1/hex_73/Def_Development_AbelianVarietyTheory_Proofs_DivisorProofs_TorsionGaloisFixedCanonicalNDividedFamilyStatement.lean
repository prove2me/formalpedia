-- Prove2me | Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGaloisFixedCanonicalNDividedFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGaloisFixedCanonicalNDividedFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:07:53.507483+00:00
-- url     : https://prove2.me/theorems/e1735b36-782e-54ab-b047-735a3f1dfdc2
-- title:
--   Torsion Galois Fixed Canonical NDivided Family Statement
-- statement:
--   Definitions and structural lemmas for Torsion Galois Fixed Canonical NDivided Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionGaloisFixedCanonicalNDividedFamilyStatement.lean

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionGaloisFixedCanonicalNDividedFamily
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum


