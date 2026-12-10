-- Prove2me | solution 1 for Formalism.L2.Col.twAnQ_twCst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:09.467644+00:00
-- url     : https://prove2.me/submissions/06097190-e6af-45c2-b8be-412658213ec0

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_a8.hex_84.Thm_Formalism_L2_Col_twAnQ_of
import Theorems.hex_56.hex_20.Thm_Formalism_L2_Col_twCst_D_Q
import Theorems.hex_a1.hex_4e.Thm_Formalism_L2_Col_twCst_ok
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {G : ChGlob X R.m} {m2 : ℕ} (hm : R.m = m2 + 2) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (hK : TwCstQ (Pr := Pr) sel mu G) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) :
    TwAnQ Ch sel mu (twCst Ch sel mu G) m2 := by
  have h2 := R.two_le_m
  refine twAnQ_of hm hd (twCst_ok hPr hCh h4 hK) (by show m2 + 1 ≤ R.m + 1; omega) (by show m2 + 1 ≤ R.m + 1; omega)
    (by show m2 + 1 ≤ R.m; omega) (fun P hP => by rw [twCst_D_Q hP]; omega) (fun P hP => ?_)
  exact_mod_cast (hd P hP).1.ne_zero
end Formalism.L2.Col
