-- Prove2me | Definitions.hex_4d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigLineBundleKodairaLemma
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigLineBundleKodairaLemma
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:37.646073+00:00
-- url     : https://prove2.me/theorems/4d05ac35-9d71-5b18-8715-956d9c7dbde9
-- title:
--   Big Line Bundle Kodaira Lemma
-- statement:
--   Definitions and structural lemmas for Big Line Bundle Kodaira Lemma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigLineBundleKodairaLemma.lean

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsSeparateQuotientGenericFibreDescends
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalSectionsPolynomialGrowth
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDivOfGlobalSectionPowNumEquivMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KodairaLemma
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.QuotSep
end GlobalTheory.KodairaLemma


