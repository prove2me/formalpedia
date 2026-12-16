-- Prove2me | Definitions.hex_3c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerMatrixEqZeroOffConjBlocksStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerMatrixEqZeroOffConjBlocksStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:28.881914+00:00
-- url     : https://prove2.me/theorems/3c4b06b9-5f78-576e-bc29-08b3e6f88a9a
-- title:
--   Cech Kodaira Spencer Matrix Eq Zero Off Conj Blocks Statement
-- statement:
--   Definitions and structural lemmas for Cech Kodaira Spencer Matrix Eq Zero Off Conj Blocks Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechKodairaSpencerMatrixEqZeroOffConjBlocksStatement.lean

import Mathlib
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerMatrixEqZeroOffConjBlocks
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical


