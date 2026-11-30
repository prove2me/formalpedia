-- Prove2me | solution 1 for RootFieldNumerics.M5.alt_rho_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:39.857884+00:00
-- url     : https://prove2.me/submissions/fb8ccd0b-5b3b-4061-bd0f-df76cfb4a568

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltEqZero
import Theorems.hex_91.hex_01.Thm_RootFieldNumerics_M5_alt_pk_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.M5
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics.M5
theorem _root_.solution (τ : Ψ) (m : ℕ) (hm : 1 ≤ m) (G : RP Ψ N) : alt rho (pk τ m * G) = 0 :=
  alt_pk_zero rho τ (fun _ => rfl) m hm G
end RootFieldNumerics.M5
