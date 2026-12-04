-- Prove2me | Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:51:28.182885+00:00
-- url     : https://prove2.me/theorems/58ad9cc7-ae37-5eb7-aba6-c7afcd5a8307
-- title:
--   Character Expansion Weight Compat Statement
-- statement:
--   Definitions and structural lemmas for Character Expansion Weight Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompatStatement.lean

import Mathlib
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


