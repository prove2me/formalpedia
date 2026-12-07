-- Prove2me | Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageFormsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:57:02.086955+00:00
-- url     : https://prove2.me/theorems/b0e08b5a-8b28-5909-98a4-10198af6a861
-- title:
--   Rank Growth Line Bundle Sections Le Image Forms Statement
-- statement:
--   Definitions and structural lemmas for Rank Growth Line Bundle Sections Le Image Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLineBundleSectionsLeImageFormsStatement.lean

import Mathlib
import Definitions.hex_8f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLineBundleSectionsLeImageForms
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.CompHt
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)


