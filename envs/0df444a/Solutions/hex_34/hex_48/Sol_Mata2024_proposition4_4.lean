-- Prove2me | solution 1 for Mata2024.proposition4_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:14:31.96421+00:00
-- url     : https://prove2.me/submissions/6fe8c211-1a63-46da-93bd-4b7859c2ee24
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_d4.Thm_Mata2024_theorem3_1
import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Theorems.hex_05.hex_73.Thm_Mata2024_remark4_5
import Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
import Theorems.hex_96.hex_0e.Thm_Mata2024_corollary4_1
import Theorems.hex_30.hex_03.Thm_Mata2024_gamma_contraction
import Theorems.hex_4d.hex_a9.Thm_Mata2024_proposition4_1
import Theorems.hex_81.hex_8e.Thm_Mata2024_Bridges_terminalOptMonotone
import Theorems.hex_cb.hex_ee.Thm_Mata2024_Bridges_hatMonotone
import Theorems.hex_d6.hex_39.Thm_Mata2024_Bridges_geometricSqueeze
import Theorems.hex_76.hex_94.Thm_Mata2024_Bridges_dspaceClosed
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem regimePayoff {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (f : ℝ → E → ℝ) (hf : Dspace S β f) (i : E) :
    Payoff (fun y => hat S β f y i) (S.q i+exitRate S i) (exitRate S i) β := by
  have H := hS.1.2.2.1 i
  have hq : 0 < S.q i := H.2.2.1
  have hr : 0 < exitRate S i := H.2.2.2.1
  have hβ₀ : 0 ≤ β := (zero_lt_one.trans hβ).le
  have hratio : 1 < (S.q i+exitRate S i)/exitRate S i := by
    exact (lt_div_iff₀ hr).2 (by linarith)
  have hbound : β ≤ β*(S.q i+exitRate S i)/exitRate S i := by
    rw [mul_div_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio.le hβ₀
  obtain ⟨hC,hL,hD,l,hl₀,hl₁,hl⟩ := hf.2 i
  refine ⟨(Mata2024.hat_properties S hS β hβ).1 f hf.1 i |>.1,?_,hC,?_,
    hD.trans hbound,l,hl₀,hl₁.trans_lt hratio,hl⟩
  · intro x hx y hy hxy
    exact sub_nonneg.mp (hL x hx y hxy).1
  · intro x hx y hxy
    exact ⟨(hL x hx y hxy).1,(hL x hx y hxy).2.trans
      (mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hxy))⟩

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (lo hi : ℝ → E → ℝ) (hl : Dspace S β lo) (hh : Dspace S β hi) (hd : supDist lo hi < ⊤) (hb : ∀ x ≥ 0, ∀ i, lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i) :
  let l := fun n : ℕ => (Gamma S β)^[n] lo;
    let h := fun n : ℕ => (Gamma S β)^[n] hi;
    (∀ n x, 0 ≤ x → ∀ i, l n x i ≤ V S β x i ∧ V S β x i ≤ h n x i) ∧
    (∀ n, supDist (l n) (h n) ≤ (ENNReal.ofReal (K S))^n * supDist lo hi) ∧
    Tendsto (fun n => supDist (l n) (V S β)) atTop (𝓝 0) ∧
    Tendsto (fun n => supDist (h n) (V S β)) atTop (𝓝 0) ∧ Dspace S β (V S β) := by
  dsimp only
  have inv (f : ℝ → E → ℝ) (hf : Dspace S β f) : Dspace S β (Gamma S β f) :=
    (Mata2024.remark4_5 S hS β hβ f hf).1
  obtain ⟨hV,hOpt,_,_⟩ := Mata2024.map_value_bounds S hS β hβ
  have hK := (Mata2024.corollary4_1 S hS β hβ).2.1
  have hG := (Mata2024.gamma_contraction S hS β hβ).2
  have EVal (f : ℝ → E → ℝ) (hf : Dspace S β f) (x : ℝ) (hx : 0 ≤ x) (i : E) :
      terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β f y i) =
        (Gamma S β f x i : EReal) := by
    have H := hS.1.2.2.1 i
    letI : IsProbabilityMeasure (S.Psingle i) := H.1
    have T := Mata2024.theorem3_1 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
      (S.q i) (exitRate S i) β H.2.2.1 H.2.2.2.1 hβ (fun y => hat S β f y i)
      (regimePayoff S hS β hβ f hf i) (hS.2.1 i).2
    have eq := (T.2 x hx).2.2
    unfold Gamma
    rw [eq,EReal.toReal_coe]
  have EV (x : ℝ) (hx : 0 ≤ x) (i : E) :
      terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β (V S β) y i) =
        (V S β x i : EReal) :=
    ((Mata2024.proposition4_1 S hS β hβ x hx i).1).symm.trans (hOpt x hx i)
  have lower (f : ℝ → E → ℝ) (hf : Dspace S β f)
      (hZ : ∀ x ≥ 0, ∀ i, f x i ≤ V S β x i) (x : ℝ) (hx : 0 ≤ x) (i : E) :
      Gamma S β f x i ≤ V S β x i := by
    apply EReal.coe_le_coe_iff.mp
    rw [← EVal f hf x hx i,← EV x hx i]
    exact Mata2024.Bridges.terminalOptMonotone (S.single i) (S.q i) (exitRate S i) β x
      (hS.1.2.2.1 i).2.2.2.1.le _ _
      (fun y => Mata2024.Bridges.hatMonotone S hS β f (V S β) hf.1 hV hZ y i)
  have upper (f : ℝ → E → ℝ) (hf : Dspace S β f)
      (hZ : ∀ x ≥ 0, ∀ i, V S β x i ≤ f x i) (x : ℝ) (hx : 0 ≤ x) (i : E) :
      V S β x i ≤ Gamma S β f x i := by
    apply EReal.coe_le_coe_iff.mp
    rw [← EVal f hf x hx i,← EV x hx i]
    exact Mata2024.Bridges.terminalOptMonotone (S.single i) (S.q i) (exitRate S i) β x
      (hS.1.2.2.1 i).2.2.2.1.le _ _
      (fun y => Mata2024.Bridges.hatMonotone S hS β (V S β) f hV hf.1 hZ y i)
  obtain ⟨hb1,hb2,hlimL,hlimH⟩ := Mata2024.Bridges.geometricSqueeze (Dspace S β)
    (Gamma S β) (V S β) lo hi (ENNReal.ofReal (K S)) (by simpa using hK) hl hh hd hb inv lower upper hG
  refine ⟨hb1,hb2,hlimL,hlimH,?_⟩
  apply Mata2024.Bridges.dspaceClosed S hS β hβ (fun n => (Gamma S β)^[n] lo) (V S β) hV _ hlimL
  intro n
  induction n with
  | zero => exact hl
  | succ n ih => rw [Function.iterate_succ_apply']; exact inv _ ih
