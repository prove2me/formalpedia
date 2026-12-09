-- Prove2me | solution 1 for Formalism.L2.Col.twIdx_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:34.837675+00:00
-- url     : https://prove2.me/submissions/c5109a3e-39aa-4bd9-b2ad-f4e1c1d085aa

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Theorems.hex_73.hex_e3.Thm_Formalism_L2_Col_twIdx_ok_of
import Theorems.hex_fb.hex_e1.Thm_Formalism_L2_Col_ciMuq_tie
import Theorems.hex_ea.hex_6d.Thm_Formalism_L2_Col_ookXiUnit
import Theorems.hex_56.hex_20.Thm_Formalism_L2_Col_twCst_D_Q
import Theorems.hex_6a.hex_74.Thm_Formalism_L2_Col_twCst_base
import Theorems.hex_7d.hex_a6.Thm_Formalism_L2_Col_twCst_weil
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
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X R.m)
    {e : Fin R.m → X.Tau → ℚ} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied G.σ₀ e G.mu0 eta) (hW : Ch.WeilTied G.σ₀ G.xi0)
    (hval : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    (hm : R.m = m2 + 2) (hQG : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1)
    (hK : TwCstQ (Pr := Pr) sel mu G) (hF : TwFinQ X Pr R true) (hN : TwNormDC Ch sel mu (twCst Ch sel mu G) m2)
    (hC : TwChrQ Ch sel mu (twCst Ch sel mu G) m2) (hZ : TwZeroQ Ch sel mu (twCst Ch sel mu G))
    (hAn : TwAnQ Ch sel mu (twCst Ch sel mu G) m2) :
    (twIdx Ch sel mu (twCst Ch sel mu G) m2).Ok Ch sel mu (twCst Ch sel mu G) G m2 := by
  have h2 := R.two_le_m
  refine twIdx_ok_of Ch sel mu (twCst Ch sel mu G) m2 (twCst_base hX hPr hCh h4 hK hm) rfl G hT
    (fun P => if hP : P.1 ∈ Pr.vGs then ookXiUnit hCh hW P.1 hP else hK.xi0 P hP) (twCst_weil hX hPr hCh hW hK)
    (fun i h P hP => ?_) (fun i h P hP qu hqu => ?_) (by show R.m ≤ R.m + 1; omega) (by show 1 ≤ R.m + 1; omega)
    (fun P hP => by rw [twCst_D_Q hP]; show 2 * R.m ≤ 2 * R.m; exact le_refl _)
    (fun P hP => by rw [twCst_D_Q hP]; omega) hQG hd hF hN hC hZ hAn
  · show twMuq Ch sel mu G (i + 1) P = _
    unfold twMuq
    rw [if_neg hP, dif_pos (by omega)]
    rfl
  · show G.σ₀ (twMuq Ch sel mu G (i + 1) P) = _
    unfold twMuq
    rw [if_pos hP]
    exact ciMuq_tie G _ hval i h P hP qu hqu
end Formalism.L2.Col
