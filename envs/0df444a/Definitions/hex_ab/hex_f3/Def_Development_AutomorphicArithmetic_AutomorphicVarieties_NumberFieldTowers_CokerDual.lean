-- Prove2me | Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:48.751989+00:00
-- url     : https://prove2.me/theorems/abf3d6b8-6a2f-500a-93c6-9ceaeaa7d3d8
-- title:
--   Coker Dual
-- statement:
--   Definitions and structural lemmas for Coker Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/CokerDual.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_6b.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DualKer
import Definitions.hex_dd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LenDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


