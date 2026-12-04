-- Prove2me | solution 1 for Formalism.L2.Col.ookXiInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:21.152627+00:00
-- url     : https://prove2.me/submissions/cdf841c6-9b1a-4e00-9a6a-2212e27f9f8b

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_84.hex_e1.Thm_Formalism_L2_Col_ookC
import Theorems.hex_bd.hex_ed.Thm_Formalism_L2_Col_ookSupp
import Theorems.hex_6c.hex_9c.Thm_Formalism_L2_Col_ookRedPsi
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_ad.hex_8a.Thm_Formalism_L2_Col_firstUnfolding_add_eq_self_of_intAt_div
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_Col_ocbS_atN_of_lt
import Theorems.hex_c3.hex_75.Thm_Formalism_L2_Col_ocbS_eN_single
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (c : LocCst X (rowSG Pr sel mu)) (hs : c.sharp = true) {m2 i : ℕ} (hm : R.m = m2 + 2)
    (hi : i < m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    (hψ : ∀ a, IntAt P.1 a → c.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)) (σ : X.K →+* ℂ)
    (hA : R.m ≤ c.A) (hB : c.B = 1) (x z : HomE X.E (R.N i) (R.N (i + 1)))
    (hz : ∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ c.B)⁻¹ * z (Pi.single s 1) l)) :
    XiAt Ch sel mu c i P 1 1 (x + z) = XiAt Ch sel mu c i P 1 1 x := by
  obtain ⟨Ψr, hred⟩ := ookRedPsi Ch sel mu hX hPr c hs hm hi P hP σ
  have hAc : cOf R (i + 1) + 1 ≤ c.A := by unfold cOf; omega
  have hz' : ∀ l s, l < R.N (i + 1) → s < R.N i → IntAt P.1 (Loc.atN (z (Loc.eN X.E (R.N i) s)) l / (qOf P.1 : X.E)) := by
    intro l s hl hs
    have h1 := hz ⟨s, hs⟩ ⟨l, hl⟩
    rw [hB, pow_one, inv_mul_eq_div] at h1
    rw [ocbS_eN_single hs, ocbS_atN_of_lt _ hl]
    exact h1
  unfold XiAt
  congr 1
  exact firstUnfolding_add_eq_self_of_intAt_div (ciQ_mem P.1) (ciQ_notMem_sq hX hPr hP) (ciQOf_prime hPr hP) (ciCard P.1) (ookC hm hi) σ
    (omPhi Ch sel mu c i P 1 1) Ψr (ookSupp Ch sel mu c hs hm hi P hP) hred (c.psi P) (fun u => σ (psi0P Ch P.1 u))
    (fun a ha => by rw [hψ a ha]) hAc (by rw [hB]) x z hz'
end Formalism.L2.Col
