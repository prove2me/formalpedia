-- Prove2me | Definitions.hex_c3.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_LevPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_LevPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T13:40:11.952825+00:00
-- url     : https://prove2.me/theorems/c3f66883-b76f-5917-b330-6d9b28885f5d
-- title:
--   Lev Pow
-- statement:
--   Definitions and structural lemmas for Lev Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/LevPow.lean

import Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (unitIdl)
namespace UpperTheory.V.Af.Tw
end UpperTheory.V.Af.Tw


