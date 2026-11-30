-- Prove2me | solution 1 for Formalism.UG.P.satake_res_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:23:58.370997+00:00
-- url     : https://prove2.me/submissions/ee3a239c-6d45-468d-9b81-e00a3310bb86

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_d5.hex_cd.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeComb
import Definitions.hex_d4.hex_f5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeMat
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_d9.hex_8f.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Satake
import Theorems.hex_cb.hex_6d.Thm_Formalism_UG_P_satake_card_res
import Theorems.hex_68.hex_e7.Thm_Formalism_UG_P_satake_two_le_qV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
  {ϖ : v.adicCompletion F} (hϖ : ϖ ∈ Ov F v) (hu : IsUnifV F v ϖ)
include hu
namespace Formalism.UG.P
theorem _root_.solution : Finite (satakeRes (Ov F v) ⟨ϖ, hϖ⟩) := by
  apply Nat.finite_of_card_ne_zero
  rw [satake_card_res v hϖ hu]
  have := satake_two_le_qV v
  omega
end Formalism.UG.P
