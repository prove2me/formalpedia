-- Prove2me | solution 1 for Mata2024.gamma_contraction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T13:15:31.849776+00:00
-- url     : https://prove2.me/submissions/73feef5f-0a94-4149-a870-4742e3feb4e5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_d4.Thm_Mata2024_theorem3_1
import Theorems.hex_79.hex_22.Thm_Mata2024_lemma2_1
import Theorems.hex_05.hex_73.Thm_Mata2024_remark4_5
import Theorems.hex_96.hex_0e.Thm_Mata2024_corollary4_1
import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem affineGrowth {E : Type} (f : ℝ → E → ℝ) (i : E) (β : ℝ)
    (hc : ContinuousOn (fun x => f x i) (Ici 0))
    (C : ℝ) (hC : ∀ x ≥ 0, |f x i| ≤ C*(1+x)) :
    Continuous (fun x => affineExtend β f x i) ∧
      ∀ x, |affineExtend β f x i| ≤ (max C 0 + |β|)*(1+|x|) := by
  have HC : 0 ≤ C := by simpa using (abs_nonneg (f 0 i)).trans (hC 0 le_rfl)
  have he (x : ℝ) : affineExtend β f x i = f (max 0 x) i + β * min x 0 := by
    by_cases h : x ≤ 0
    · simp [affineExtend,h,max_eq_left h,min_eq_left h,add_comm]
    · have h' : 0 ≤ x := (lt_of_not_ge h).le
      simp [affineExtend,h,max_eq_right h',min_eq_right h']
  refine ⟨?_,?_⟩
  · have h₁ : Continuous (fun x => f (max 0 x) i) :=
      hc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have h₂ : Continuous (fun x : ℝ => β * min x 0) :=
      continuous_const.mul (continuous_id.min continuous_const)
    apply Continuous.congr (h₁.add h₂)
    intro x
    exact (he x).symm
  · intro x
    rw [he,max_eq_left HC]
    have hm : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
    have hn : |min x 0| ≤ |x| := by
      by_cases h : x ≤ 0
      · simp [min_eq_left h]
      · simp [min_eq_right (lt_of_not_ge h).le]
    calc
      _ ≤ |f (max 0 x) i| + |β * min x 0| := abs_add_le _ _
      _ ≤ C*(1+|x|) + |β| * |x| := by
        rw [abs_mul]
        exact add_le_add ((hC _ (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left (by linarith) HC))
          (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
      _ ≤ (C+|β|)*(1+|x|) := by nlinarith [abs_nonneg β]

private theorem convolutionGrowth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (g : ℝ → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, |g y| ≤ C*(1+|y|)) :
    ∀ x, Integrable (fun z => g (x+z)) μ := by
  have hz : Integrable (fun z : ℝ => |z|) μ := hμ.abs
  let A (x z : ℝ) := C*(1+|x|+|z|)
  have hAi (x : ℝ) : Integrable (A x) μ :=
    ((integrable_const (1+|x|)).add hz).const_mul C
  have hbound (x z : ℝ) : |g (x+z)| ≤ A x z :=
    (hG _).trans (mul_le_mul_of_nonneg_left (by linarith [abs_add_le x z]) hC)
  have hm (x : ℝ) : Continuous (fun z => g (x+z)) := hg.comp (continuous_const.add continuous_id)
  have hi (x : ℝ) : Integrable (fun z => g (x+z)) μ :=
    (hAi x).mono' (hm x).aestronglyMeasurable (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hbound x z))
  exact hi

private theorem hatMonotone {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ)
    (f h : ℝ → E → ℝ) (hf : Bspace f) (hh : Bspace h)
    (hab : ∀ x ≥ 0, ∀ i, f x i ≤ h x i) (x : ℝ) (i : E) :
    hat S β f x i ≤ hat S β h x i := by
  classical
  unfold hat
  apply Finset.sum_le_sum
  intro j hj
  have hij := (Finset.mem_filter.mp hj).2
  have H := hS.1.2.2.1 i
  obtain ⟨hr,hμ⟩ := H.2.2.2.2 j hij.symm
  letI : IsProbabilityMeasure (S.jumpLaw i j) := hμ
  have hi (g : ℝ → E → ℝ) (hg : Bspace g) :
      Integrable (fun z => affineExtend β g (x+z) j) (S.jumpLaw i j) := by
    obtain ⟨C,hC⟩ := (hg j).2
    obtain ⟨hcont,hB⟩ := affineGrowth g j β (hg j).1 C hC
    exact (convolutionGrowth (S.jumpLaw i j) (hS.2.2 i j hij.symm)
      (fun z => affineExtend β g z j) hcont (max C 0 + |β|) (by positivity) hB) x
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hr H.2.2.2.1.le)
  refine integral_mono (hi f hf) (hi h hh) ?_
  intro z
  by_cases hx : x+z ≤ 0
  · simpa only [affineExtend,if_pos hx,add_le_add_iff_left] using hab 0 le_rfl j
  · simpa only [affineExtend,if_neg hx] using hab (x+z) (lt_of_not_ge hx).le j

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
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  (∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h →
      (∀ x ≥ 0, ∀ i, f x i ≤ h x i) → ∀ x ≥ 0, ∀ i, Gamma S β f x i ≤ Gamma S β h x i) ∧
    ∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h → supDist f h < ⊤ →
      supDist (Gamma S β f) (Gamma S β h) ≤ ENNReal.ofReal (K S)*supDist f h := by
  classical
  have H (i : E) := hS.1.2.2.1 i
  have hT (f : ℝ → E → ℝ) (hf : Dspace S β f) (i : E) := by
    letI : IsProbabilityMeasure (S.Psingle i) := (H i).1
    exact Mata2024.theorem3_1 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
      (S.q i) (exitRate S i) β (H i).2.2.1 (H i).2.2.2.1 hβ
      (fun y => hat S β f y i) (regimePayoff S hS β hβ f hf i) (hS.2.1 i).2
  have hFinite (f : ℝ → E → ℝ) (hf : Dspace S β f) (x : ℝ) (hx : 0 ≤ x) (i : E) :
      terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β f y i) =
        (Gamma S β f x i : EReal) := by
    have eq := ((hT f hf i).2 x hx).2.2
    unfold Gamma
    rw [eq,EReal.toReal_coe]
  have hMax (b : E → ℝ) (hb : Barriers S b) (f : ℝ → E → ℝ)
      (hf : Dspace S β f) (x : ℝ) (hx : 0 ≤ x) (i : E) : Tb S β b f x i ≤ Gamma S β f x i := by
    letI : IsProbabilityMeasure (S.Psingle i) := (H i).1
    have hl := Mata2024.lemma2_1 (S.Psingle i) (S.Fsingle i) (S.single i) (hS.2.1 i).1
      (S.q i) (exitRate S i) β (H i).2.2.1 (H i).2.2.2.1 hβ
      (fun y => hat S β f y i) (regimePayoff S hS β hβ f hf i) (b i) x (hb i)
    apply EReal.coe_le_coe_iff.mp
    change (barrierValue (S.single i) (S.q i) (exitRate S i) β (b i) x
      (fun y => hat S β f y i) : EReal) ≤ (Gamma S β f x i : EReal)
    rw [← hl.2.2.2,← hFinite f hf x hx i]
    exact le_iSup_of_le ⟨_,hl.1⟩ le_rfl
  constructor
  · intro f h hf hh hab x hx i
    apply EReal.coe_le_coe_iff.mp
    rw [← hFinite f hf x hx i,← hFinite h hh x hx i]
    apply iSup_mono
    intro π
    unfold terminalValue terminalReward
    have hab' (y : ℝ) := hatMonotone S hS β f h hf.1 hh.1 hab y i
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (H i).2.2.2.1.le)
    apply EReal.sub_le_sub
    · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      exact lintegral_mono (fun ω => lintegral_mono (fun t => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hab' _) (Real.exp_nonneg _))))
    · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      exact lintegral_mono (fun ω => lintegral_mono (fun t => ENNReal.ofReal_le_ofReal
        (neg_le_neg (mul_le_mul_of_nonneg_left (hab' _) (Real.exp_nonneg _)))))
  · intro f h hf hh hd
    obtain ⟨_,bf,hbf,eqf⟩ := Mata2024.remark4_5 S hS β hβ f hf
    obtain ⟨_,bh,hbh,eqh⟩ := Mata2024.remark4_5 S hS β hβ h hh
    obtain ⟨hK0,hK1,hC⟩ := Mata2024.corollary4_1 S hS β hβ
    let D := ENNReal.ofReal (K S)*supDist f h
    have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.ne
    have hBound (b : E → ℝ) (hb : Barriers S b) (x : ℝ) (hx : 0 ≤ x) (i : E) :
        |Tb S β b f x i - Tb S β b h x i| ≤ D.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hD).mp
      refine le_trans ?_ (hC b f h hb hf.1 hh.1 hd)
      unfold supDist
      exact le_iSup_of_le x (le_iSup_of_le i (by simp [hx]))
    unfold supDist
    apply iSup_le
    intro x
    apply iSup_le
    intro i
    by_cases hx : 0 ≤ x
    · simp only [if_pos hx]
      apply (ENNReal.ofReal_le_iff_le_toReal hD).mpr
      have hbf' := (abs_le.mp (hBound bf hbf x hx i)).2
      have hbh' := (abs_le.mp (hBound bh hbh x hx i)).1
      have hab := hMax bf hbf h hh x hx i
      have hba := hMax bh hbh f hf x hx i
      rw [← eqf x hx i] at hbf'
      rw [← eqh x hx i] at hbh'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [hx]
