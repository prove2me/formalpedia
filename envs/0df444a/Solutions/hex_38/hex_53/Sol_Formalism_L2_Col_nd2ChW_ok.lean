-- Prove2me | solution 1 for Formalism.L2.Col.nd2ChW_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:48.355879+00:00
-- url     : https://prove2.me/submissions/a78433e6-01d4-4e57-ab9f-34b040717c31

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_bd.hex_29.Thm_Formalism_L2_Col_ciWeilChars_ok
import Theorems.hex_38.hex_08.Thm_Formalism_L2_Col_xi_unit_at_gaussian_primes
import Theorems.hex_fd.hex_de.Thm_Formalism_L2_Col_Chars_ofHecke_ok
import Theorems.hex_ad.hex_66.Thm_Formalism_L2_Col_exampleCharacters_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (h : ToyHeckeCondition LL hLL) : (nd2ChW LL hLL h).Ok :=
  ciWeilChars_ok (examplePrimes_ok LL hLL) (Chars.ofHecke_ok (exampleCharacters_ok LL hLL) _ _ _) (toyComplexEmbedding LL hLL) _ _ (nd2Zeta_sig LL hLL)
    (xi_unit_at_gaussian_primes LL hLL)
end Formalism.L2.Col
