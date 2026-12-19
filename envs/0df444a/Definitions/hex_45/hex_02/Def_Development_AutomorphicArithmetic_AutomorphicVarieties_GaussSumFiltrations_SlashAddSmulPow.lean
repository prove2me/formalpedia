-- Prove2me | Definitions.hex_45.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_SlashAddSmulPow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T13:41:28.359495+00:00
-- url     : https://prove2.me/theorems/45027290-a808-5aeb-a02f-c73b77f2ca78
-- title:
--   Slash Add Smul Pow
-- statement:
--   Definitions and structural lemmas for Slash Add Smul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/SlashAddSmulPow.lean

import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
namespace GlobalTheory.HilbertThetaSeries
end GlobalTheory.HilbertThetaSeries


