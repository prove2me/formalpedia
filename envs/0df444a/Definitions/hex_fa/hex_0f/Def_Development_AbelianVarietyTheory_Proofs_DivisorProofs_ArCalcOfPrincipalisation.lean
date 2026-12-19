-- Prove2me | Definitions.hex_fa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArCalcOfPrincipalisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArCalcOfPrincipalisation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T17:14:04.150061+00:00
-- url     : https://prove2.me/theorems/fa0f3aa6-0741-5093-8755-fdbd4e2a31a4
-- title:
--   Ar Calc Of Principalisation
-- statement:
--   Definitions and structural lemmas for Ar Calc Of Principalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArCalcOfPrincipalisation.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_39.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormChernIntegrableOfPrincipalisationStatement
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchLogNormReciprocityOfPrincipalisationStatement
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionCalculusCycleHeightsOfAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


