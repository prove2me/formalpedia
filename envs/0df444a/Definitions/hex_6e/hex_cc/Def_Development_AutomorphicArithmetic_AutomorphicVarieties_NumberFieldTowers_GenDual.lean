-- Prove2me | Definitions.hex_6e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:54:52.735589+00:00
-- url     : https://prove2.me/theorems/6ecc71c9-6b71-53fa-9b30-73192da69029
-- title:
--   Gen Dual
-- statement:
--   Definitions and structural lemmas for Gen Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/GenDual.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_e0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLen
import Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


