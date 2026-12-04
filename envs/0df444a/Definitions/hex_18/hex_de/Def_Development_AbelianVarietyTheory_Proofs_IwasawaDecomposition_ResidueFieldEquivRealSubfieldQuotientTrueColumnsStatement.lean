-- Prove2me | Definitions.hex_18.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldEquivRealSubfieldQuotientTrueColumnsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldEquivRealSubfieldQuotientTrueColumnsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:56:26.303009+00:00
-- url     : https://prove2.me/theorems/18decf5c-100c-560f-ae47-f5ba3e397d82
-- title:
--   Residue Field Equiv Real Subfield Quotient True Columns Statement
-- statement:
--   Definitions and structural lemmas for Residue Field Equiv Real Subfield Quotient True Columns Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldEquivRealSubfieldQuotientTrueColumnsStatement.lean

import Mathlib
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldEquivRealSubfieldQuotientTrueColumns
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


