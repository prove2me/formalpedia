-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.lw_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:17.599132+00:00
-- url     : https://prove2.me/submissions/54ac1226-86f8-4920-a6e0-759bc45c7fcc

import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Theorems.hex_e1.hex_44.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_c_le
import Theorems.hex_86.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_eta_le
import Theorems.hex_f1.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lw_aT_le
import Theorems.hex_b6.hex_f8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_a_ge
import Theorems.hex_5e.hex_ee.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_m_ge
import Theorems.hex_a7.hex_90.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_N_le
import Theorems.hex_a0.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_al_le
import Theorems.hex_58.hex_58.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_c_le_w
import Theorems.hex_b7.hex_6a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_lsz_le
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_70.hex_c5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_b_top
import Theorems.hex_d7.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_w_non
import Theorems.hex_ea.hex_c6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_w_top
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_7b.hex_ea.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__le_b0d27c2a0ff9
import Theorems.hex_f2.hex_1e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__nonneg_6e3082cd7a74
import Theorems.hex_4a.hex_1d.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_w___le_c71086b4fcd8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (hS : Formalism.MainNotions.SizesAt L) (hT : GatTies D)
    (hL : Formalism.MainNotions.G.LatTied hT X Y) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (t0 : Formalism.MainNotions.G.HH D)
    (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    lw_Size D L Y u w hg t0 j := by
  have hm := nc_m_ge hT u w hg
  obtain ⟨_, ht, hc, _, _, _, hloc⟩ := hL u w hg
  obtain ⟨_, hs⟩ := hloc t0 ht0
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hjm : j ≤ D.R.m := (Finset.mem_Icc.1 hj).2
  have ha := nc_a_ge (L := L)
  have hw2 := nd_w''_le (L := L)
  have hb1 := nd_b'_le (L := L)
  have hb0 := nd_b'_nonneg (L := L)
  have hc' : ((Y.Fl u w hg).c : ℝ) ≤ 4 / 5 * L.sc.b' := by
    have := lw_c_le hS
    linarith
  refine ⟨fun s => ?_, fun s => ?_⟩
  · by_cases hsT : s ∈ (Y.Fl u w hg).TT (Y.vOf u w hg t0)
    · obtain ⟨_, hTT, hab, _⟩ := hs s
      have h1 := nd_al_le (Y.Fl u w hg) (Y.vOf u w hg t0) s hsT hm
      have h2 := (hab hsT).1
      have h3 : (al ((Y.Fl u w hg).TT (Y.vOf u w hg t0)) ((D.gat u w hg).P.lam0 (Y.vOf u w hg t0)) s : ℝ) ≤
          (((Y.Fl u w hg).a (Y.vOf u w hg t0) s + ((Y.Fl u w hg).c : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2] at h3
      push_cast at h3
      have h4 : (Formalism.MainNotions.G.aL L (t0 + s.val • Formalism.MainNotions.G.hP D (D.what₂.places.resChar w)) : ℝ) ≤ 6 / 5 * L.sc.a := by
        unfold Formalism.MainNotions.G.aL
        rw [dif_pos (hTT.1 hsT)]
        exact lw_aT_le _
      linarith
    · unfold al
      rw [if_neg hsT]
      push_cast
      positivity
  · have h1 := nd_lsz_le (Y.Fl u w hg) (Y.vOf u w hg t0) s hm j hj1
    have h2 : (lsz (Y.Fl u w hg).t ((Y.Fl u w hg).TT (Y.vOf u w hg t0)) ((D.gat u w hg).P.lam0 (Y.vOf u w hg t0))
        ((Y.Fl u w hg).w (Y.vOf u w hg t0)) j s : ℝ) ≤
        (((NN (D.gat u w hg).P.m (Y.Fl u w hg).t j : ℤ) *
          (((Y.Fl u w hg).c : ℤ) + (Y.Fl u w hg).w (Y.vOf u w hg t0) j s) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have hk := hT.gat_k u w hg
    have hN1 : (NN (D.gat u w hg).P.m (Y.Fl u w hg).t j : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
      unfold NN Ranks.N
      rw [ht]
      have : (D.gat u w hg).P.m + 1 + j * (D.R.t + 1) ≤ D.R.k + D.R.m * (D.R.t + 1) := by
        rw [hk]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hjm) _
      exact_mod_cast this
    have hN := le_trans hN1 (nd_N_le hS)
    have he := lw_eta_le hS
    have hw1 : ((Y.Fl u w hg).w (Y.vOf u w hg t0) j s : ℝ) ≤ 11 / 4 * L.sc.b' := by
      by_cases hsT : s ∈ (Y.Fl u w hg).TT (Y.vOf u w hg t0)
      · have g1 := ne_w_top X Y hT hL u w hg t0 ht0 j hj s hsT
        have g2 := (ne_b_top X Y hT hL u w hg t0 ht0 hS s hsT).2
        have g3 : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hb0 (nd_x_ge (L := L))
        linarith
      · have g1 := ne_w_non X Y hT hL u w hg t0 ht0 j hj s hsT
        linarith
    have hw0 : (0 : ℝ) ≤ ((Y.Fl u w hg).c : ℝ) + ((Y.Fl u w hg).w (Y.vOf u w hg t0) j s : ℝ) := by
      have h5 := nd_c_le_w (Y.Fl u w hg) (Y.vOf u w hg t0) s j hj1
      have h6 : (((Y.Fl u w hg).c : ℤ) : ℝ) ≤ ((Y.Fl u w hg).w (Y.vOf u w hg t0) j s : ℝ) := by exact_mod_cast h5
      have h7 : (0 : ℝ) ≤ ((Y.Fl u w hg).c : ℝ) := Nat.cast_nonneg _
      push_cast at h6
      linarith
    have h8 : (NN (D.gat u w hg).P.m (Y.Fl u w hg).t j : ℝ) *
        (((Y.Fl u w hg).c : ℝ) + ((Y.Fl u w hg).w (Y.vOf u w hg t0) j s : ℝ)) ≤ L.sc.a * (4 * L.sc.a) :=
      mul_le_mul hN (by linarith) hw0 (by linarith)
    have h9 : L.sc.a * (4 * L.sc.a) = (2 * L.sc.a) ^ 2 := by ring
    linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
