-- Prove2me | solution 1 for Formalism.L2.Col.dGamAut_prime_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:07.464146+00:00
-- url     : https://prove2.me/submissions/30e01942-00d2-4729-8214-5ef0443bd260

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_d6.hex_3f.Thm_Formalism_L2_Col_dGamAut_dvd_minkM
import Theorems.hex_22.hex_94.Thm_Formalism_BasicNotions_prime_le_of_dvd_minkM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) {p : ℕ} (hp : p.Prime) (h : p ∣ dGamAut X R) : p ≤ 2 * X.f * R.N R.m + 1 := prime_le_of_dvd_minkM hp (h.trans (dGamAut_dvd_minkM hX))
end Formalism.L2.Col
