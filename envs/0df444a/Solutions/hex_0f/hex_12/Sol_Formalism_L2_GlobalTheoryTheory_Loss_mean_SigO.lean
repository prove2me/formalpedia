-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.mean_SigO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:23.741649+00:00
-- url     : https://prove2.me/submissions/62d889c7-9a7e-4047-88fa-c7cbb7dea11f

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_7d.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_sum_Sig_le
import Theorems.hex_52.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_winB_eq
import Theorems.hex_d5.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_sum_Wt
import Theorems.hex_ce.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_card_Wt
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB
import Theorems.hex_1a.hex_2b.Thm_Formalism_MainNotions_Lnk_wt_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) (h4 : G.MeanKappaBound (Fm.Gx x i0) Fm.GK) (p : ℕ)
    (hc : G.Cand (Fm.D x i0) (Fm.L x i0) Fm.GK p) :
    (∑ o : Lnk.Wt Fm x i0, SigO p o) / (Fintype.card (Lnk.Wt Fm x i0) : ℝ) ≤
      ((Fm.D x i0).R.m : ℝ) * ((Fm.D x i0).host.TT.card : ℝ) * (Fm.L x i0).sc.x ^ (-12 : ℝ) := by
  have hne := Lnk.wt_nonempty (i0 := i0) hx
  have hcard : (0 : ℝ) < (Fintype.card (Lnk.Wt Fm x i0) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hWA : (Fm.D x i0).host.TT.Nonempty → (G.winA (Fm.D x i0) (Fm.L x i0).sc).Nonempty := by
    rintro ⟨t, ht⟩
    exact ⟨(Fm.L x i0).aT ⟨t, ht⟩, Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr ((Fm.L x i0).aT_win _).1, Int.le_floor.mpr ((Fm.L x i0).aT_win _).2⟩⟩
  have hWB : (Fm.D x i0).host.TT.Nonempty → (G.winB (Fm.D x i0) Fm.GK (Fm.L x i0).sc).Nonempty := by
    rintro ⟨t, ht⟩
    rw [← pf_winB_eq hx]
    exact ⟨(Fm.L x i0).bT ⟨t, ht⟩, Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr ((Fm.L x i0).bT_ge _), Int.le_floor.mpr (Fm.bT_le x hx i0 _)⟩⟩
  rw [div_le_iff₀ hcard]
  have h1 := pf_sum_Wt (i0 := i0) hx (fun a b => G.Sig (Fm.Gx x i0) Fm.GK a b p)
  have h2 := pf_sum_Sig_le (Fm.Gx x i0) Fm.GK hWA hWB h4 p hc
  have h3 : ∑ o : Lnk.Wt Fm x i0, SigO p o =
      ∑ o : Lnk.Wt Fm x i0, G.Sig (Fm.Gx x i0) Fm.GK (aO o) (bO o) p := rfl
  rw [h3, h1, pf_card_Wt hx]
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
