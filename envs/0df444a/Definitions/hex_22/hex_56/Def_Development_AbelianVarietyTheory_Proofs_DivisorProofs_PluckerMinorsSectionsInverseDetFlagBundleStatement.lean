-- Prove2me | Definitions.hex_22.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsSectionsInverseDetFlagBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsSectionsInverseDetFlagBundleStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:55:38.616582+00:00
-- url     : https://prove2.me/theorems/22562f99-b3a9-5a22-a64f-485c20c9cb39
-- title:
--   Plucker Minors Sections Inverse Det Flag Bundle Statement
-- statement:
--   Definitions and structural lemmas for Plucker Minors Sections Inverse Det Flag Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluckerMinorsSectionsInverseDetFlagBundleStatement.lean

import Mathlib
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluckerMinorsSectionsInverseDetFlagBundle
import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker


