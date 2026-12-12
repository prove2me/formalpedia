-- Prove2me | solution 1 for GlobalTheory.CovTop.MeasUp.abs_wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:34.191316+00:00
-- url     : https://prove2.me/submissions/dbae42d1-f705-4d98-b24d-c004d158da7e

import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_16.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRatioUpperBound
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_CovTop_MeasUp_kapQ_inl
import Theorems.hex_f9.hex_e5.Thm_GlobalTheory_CovTop_MeasUp_kapQ_inr
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.MeasUp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovTop.MeasUp
theorem _root_.solution (D : D7) (i : Fin D.R.m) (t : D.what₂.Tau) {p q : ℕ} (hp : p = D.R.k + i)
    (hq : q = D.R.m - ((i : ℕ) + 1)) {B : ℝ}
    (hB : ∀ n, n < D.R.r → |((GlobalTheory.CovTop.WtShape.ent D i t n : ℚ) : ℝ)| ≤ B) (a : Fin p ⊕ Fin q) :
    |((Formalism.L2.NTheta.kapW (D.hc t) p q a : ℤ) : ℝ) + (((D.hc t).e i : ℚ) : ℝ)| ≤ B + 1 := by
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  have hi := i.2
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  obtain ⟨n, hn, hx⟩ : ∃ n, n < D.R.r ∧
      Formalism.L2.NTheta.kapQ (D.hc t) p q a + (D.hc t).e i = GlobalTheory.CovTop.WtShape.ent D i t n := by
    cases a with
    | inl a => exact ⟨a, by have := a.2; omega, kapQ_inl D i t hp hq a⟩
    | inr c => exact ⟨p + c, by have := c.2; omega, kapQ_inr D i t hp hq c⟩
  have h1 : ((Formalism.L2.NTheta.kapW (D.hc t) p q a : ℤ) : ℝ) ≤ (Formalism.L2.NTheta.kapQ (D.hc t) p q a : ℝ) := by
    unfold Formalism.L2.NTheta.kapW
    exact_mod_cast Int.floor_le _
  have h2 : (Formalism.L2.NTheta.kapQ (D.hc t) p q a : ℝ) < ((Formalism.L2.NTheta.kapW (D.hc t) p q a : ℤ) : ℝ) + 1 := by
    have h := Int.lt_floor_add_one (Formalism.L2.NTheta.kapQ (D.hc t) p q a)
    have h' : ((Formalism.L2.NTheta.kapQ (D.hc t) p q a : ℚ) : ℝ) <
        (((⌊Formalism.L2.NTheta.kapQ (D.hc t) p q a⌋ : ℤ) : ℚ) : ℝ) + 1 := by
      have := (Rat.cast_lt (K := ℝ)).2 h
      rw [Rat.cast_add, Rat.cast_one] at this
      exact this
    rw [Rat.cast_intCast] at h'
    exact h'
  have h3 : (Formalism.L2.NTheta.kapQ (D.hc t) p q a : ℝ) + (((D.hc t).e i : ℚ) : ℝ) =
      ((GlobalTheory.CovTop.WtShape.ent D i t n : ℚ) : ℝ) := by
    rw [← hx]; push_cast; ring
  obtain ⟨b1, b2⟩ := abs_le.1 (hB n hn)
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.CovTop.MeasUp
