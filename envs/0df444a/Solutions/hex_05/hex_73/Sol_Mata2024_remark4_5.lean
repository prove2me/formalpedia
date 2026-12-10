-- Prove2me | solution 1 for Mata2024.remark4_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:57:15.072364+00:00
-- url     : https://prove2.me/submissions/ee98c49e-ac53-4dfd-947c-a86f365c1e12
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Theorems.hex_15.hex_d4.Thm_Mata2024_theorem3_1
import Theorems.hex_f4.hex_2f.Thm_Mata2024_lemma3_6
import Theorems.hex_f8.hex_65.Thm_Mata2024_proposition4_3
import Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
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
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Dspace S β f) :
  Dspace S β (Gamma S β f) ∧
    ∃ b : E → ℝ, Barriers S b ∧ ∀ x ≥ 0, ∀ i, Gamma S β f x i = Tb S β b f x i := by
  classical
  let w (i : E) (x : ℝ) := hat S β f x i
  let b (i : E) := candidate (S.single i) (S.q i+exitRate S i) (exitRate S i) β (w i)
  let A (i : E) (x : ℝ) := barrierValue (S.single i) (S.q i) (exitRate S i) β (b i) x (w i)
  have hp (i : E) : Payoff (w i) (S.q i+exitRate S i) (exitRate S i) β :=
    regimePayoff S hS β hβ f hf i
  have H (i : E) := hS.1.2.2.1 i
  have hT (i : E) := by
    letI : IsProbabilityMeasure (S.Psingle i) := (H i).1
    exact Mata2024.theorem3_1 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
      (S.q i) (exitRate S i) β (H i).2.2.1 (H i).2.2.2.1 hβ (w i) (hp i) (hS.2.1 i).2
  have hb : Barriers S b := fun i => (hT i).1
  have hval (x : ℝ) (hx : 0 ≤ x) (i : E) : Gamma S β f x i = A i x := by
    unfold Gamma
    rw [((hT i).2 x hx).2.2,EReal.toReal_coe]
  have hdens (i : E) := by
    letI : IsProbabilityMeasure (S.Psingle i) := (H i).1
    exact Mata2024.lemma3_6 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
      (S.q i) (exitRate S i) β (H i).2.2.1 (H i).2.2.2.1 hβ (w i) (hp i) (hS.2.1 i).2
  have hspace : Bspace (Gamma S β f) := by
    intro i
    obtain ⟨d,e,hd,_,_⟩ := (hdens i).2.2
    obtain ⟨c₁,c₂,h₁,h₂,Hc⟩ := hd.2.2.2
    refine ⟨hd.1.continuousOn.congr (fun x hx => hval x hx i),c₁+c₂,?_⟩
    intro x hx
    rw [hval x hx i]
    have H := Hc x
    rw [abs_of_nonneg hx] at H
    exact H.le.trans (by nlinarith [mul_nonneg h₂.le hx])
  refine ⟨Mata2024.proposition4_3 S hS β hβ _ hspace ?_,b,hb,?_⟩
  · intro i
    have Hc : ConcaveOn ℝ (Ici 0) (A i) :=
      (hdens i).1.subset (subset_univ _) (convex_Ici 0)
    refine ⟨Hc.congr (fun x hx => (hval x hx i).symm),?_,1,by norm_num,?_⟩
    · intro x hx y hxy
      rw [hval x hx i,hval y (hx.trans hxy) i]
      have hs := (hdens i).2.1 x y hxy
      exact ⟨(sub_nonneg.mpr hxy).trans hs.1,hs.2⟩
    · have hEventually : (fun x => rightSlope (fun y => Gamma S β f y i) x) =ᶠ[atTop]
          (fun _ => (1:ℝ)) := by
        filter_upwards [eventually_gt_atTop (max 0 (b i))] with x hx
        have hx₀ : 0 ≤ x := ((le_max_left _ _).trans hx.le)
        have hxb : b i < x := (le_max_right _ _).trans_lt hx
        letI : IsProbabilityMeasure (S.Psingle i) := (H i).1
        have H' := Mata2024.lemma3_3 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
          (S.q i) (exitRate S i) β (H i).2.2.1 (H i).2.2.2.1 hβ (w i) (hp i) (b i) (hb i)
        have hder : HasDerivAt (A i) 1 x := H'.2.2.1 x hxb
        have he : (fun δ : ℝ => (A i (x+δ)-A i x)/δ) =ᶠ[𝓝[>] (0:ℝ)]
            (fun δ => (Gamma S β f (x+δ) i-Gamma S β f x i)/δ) := by
          filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with δ hδ
          rw [hval x hx₀ i,hval (x+δ) (add_nonneg hx₀ hδ.le) i]
        exact ((hder.tendsto_slope_zero_right.congr' (by simpa [div_eq_mul_inv,mul_comm] using he))).limUnder_eq
      exact (tendsto_congr' hEventually).2 tendsto_const_nhds
  · intro x hx i
    exact hval x hx i
