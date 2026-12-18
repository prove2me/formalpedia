-- Prove2me | solution 1 for PriorAgnosticAgg.RegBO_le_of_two_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:52:37.810806+00:00
-- url     : https://prove2.me/submissions/854b8a29-d567-4ea4-ad53-cfa5d5c9ce95

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set


/-- 1D: if every two-point mixture with mean `lam` has `k`-value at most `c`, then `k` has an affine
majorant through `(lam, c)` on `[0,1]`. -/
lemma affine_majorant (k : ℝ → ℝ) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∃ s : ℝ, ∀ p ∈ Icc (0:ℝ) 1, k p ≤ c + s * (p - lam) := by
  have hlam : k lam ≤ c := by
    have := hc 1 ⟨zero_le_one, le_rfl⟩ lam ⟨h0.le, h1.le⟩ lam ⟨h0.le, h1.le⟩ (by ring)
    linarith
  -- key chord inequality
  have key : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < lam → lam < b →
      (k b - c) / (b - lam) ≤ (c - k a) / (lam - a) := by
    intro a ha b hb hal hlb
    have hba : 0 < b - a := by linarith
    set α := (b - lam) / (b - a) with hα
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hba.le
    have hα1 : α ≤ 1 := by rw [hα, div_le_one hba]; linarith
    have hmix : α * a + (1 - α) * b = lam := by
      rw [hα]; field_simp; ring
    have := hc α ⟨hα0, hα1⟩ a ha b hb hmix
    have h1' : 1 - α = (lam - a) / (b - a) := by rw [hα]; field_simp; ring
    rw [h1', hα] at this
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have e : (b - lam) / (b - a) * k a + (lam - a) / (b - a) * k b
        = ((b - lam) * k a + (lam - a) * k b) / (b - a) := by field_simp
    rw [e, div_le_iff₀ hba] at this
    nlinarith
  set T := (fun b => (k b - c) / (b - lam)) '' Ioc lam 1 with hT
  have hne : T.Nonempty := ⟨_, mem_image_of_mem _ (show (1:ℝ) ∈ Ioc lam 1 from ⟨h1, le_rfl⟩)⟩
  have hbdd : BddAbove T := by
    refine ⟨(c - k 0) / (lam - 0), ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact key 0 ⟨le_rfl, zero_le_one⟩ b ⟨by linarith [hb.1], hb.2⟩ h0 hb.1
  refine ⟨sSup T, fun p hp => ?_⟩
  rcases lt_trichotomy p lam with hpl | rfl | hpl
  · have hs : sSup T ≤ (c - k p) / (lam - p) := by
      refine csSup_le hne ?_
      rintro _ ⟨b, hb, rfl⟩
      exact key p hp b ⟨by linarith [hb.1], hb.2⟩ hpl hb.1
    rw [le_div_iff₀ (by linarith)] at hs
    nlinarith
  · simpa using hlam
  · have hs : (k p - c) / (p - lam) ≤ sSup T :=
      le_csSup hbdd (mem_image_of_mem _ ⟨hpl, hp.2⟩)
    rw [div_le_iff₀ (by linarith)] at hs
    nlinarith

lemma integrable_id_of_mem_Icc (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) : Integrable (fun p : ℝ => p) P :=
  Integrable.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [hP] with p hp
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2])

/-- 1D two-point reduction: `∫ k dP ≤ c` for every probability measure on `[0,1]` with mean `lam`. -/
lemma integral_le_of_two_point (k : ℝ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hmean : ∫ p, p ∂P = lam) (hk : Integrable k P)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∫ p, k p ∂P ≤ c := by
  obtain ⟨s, hs⟩ := affine_majorant k lam c h0 h1 hc
  have hid := integrable_id_of_mem_Icc P hP
  calc ∫ p, k p ∂P ≤ ∫ p, (c + s * (p - lam)) ∂P := by
        refine integral_mono_ae hk ((integrable_const c).add ((hid.sub (integrable_const lam)).const_mul s)) ?_
        filter_upwards [hP] with p hp using hs p hp
    _ = c := by
        have hi : Integrable (fun p : ℝ => s * (p - lam)) P := (hid.sub (integrable_const lam)).const_mul s
        rw [integral_add (integrable_const c) hi, integral_const_mul,
          integral_sub hid (integrable_const lam), hmean]
        simp

/-- 2D two-point reduction for an iterated integral. -/
lemma integral_integral_le_of_two_point (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K))
    (M : ℝ) (hM : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |K a b| ≤ M)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : ∀ᵐ p ∂P₁, p ∈ Icc (0:ℝ) 1) (hP₂ : ∀ᵐ p ∂P₂, p ∈ Icc (0:ℝ) 1) (lam c : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hm₁ : ∫ p, p ∂P₁ = lam) (hm₂ : ∫ p, p ∂P₂ = lam)
    (hc : ∀ α₁ ∈ Icc (0:ℝ) 1, ∀ a₁ ∈ Icc (0:ℝ) 1, ∀ b₁ ∈ Icc (0:ℝ) 1,
      ∀ α₂ ∈ Icc (0:ℝ) 1, ∀ a₂ ∈ Icc (0:ℝ) 1, ∀ b₂ ∈ Icc (0:ℝ) 1,
      α₁ * a₁ + (1 - α₁) * b₁ = lam → α₂ * a₂ + (1 - α₂) * b₂ = lam →
      α₁ * (α₂ * K a₁ a₂ + (1 - α₂) * K a₁ b₂) + (1 - α₁) * (α₂ * K b₁ a₂ + (1 - α₂) * K b₁ b₂)
        ≤ c) :
    ∫ p, ∫ q, K p q ∂P₂ ∂P₁ ≤ c := by
  have hsec : ∀ a, Measurable (fun q => K a q) := fun a =>
    hK.comp (measurable_const.prodMk measurable_id)
  have hsecInt : ∀ a ∈ Icc (0:ℝ) 1, Integrable (fun q => K a q) P₂ := fun a ha =>
    Integrable.of_bound (hsec a).aestronglyMeasurable M (by
      filter_upwards [hP₂] with q hq; rw [Real.norm_eq_abs]; exact hM a ha q hq)
  have hk₁m : Measurable (fun p => ∫ q, K p q ∂P₂) :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := P₂)).measurable
  have hk₁b : ∀ p ∈ Icc (0:ℝ) 1, |∫ q, K p q ∂P₂| ≤ M := by
    intro p hp
    have := norm_integral_le_of_norm_le_const (μ := P₂) (f := fun q => K p q) (C := M) (by
      filter_upwards [hP₂] with q hq; rw [Real.norm_eq_abs]; exact hM p hp q hq)
    simpa [Real.norm_eq_abs] using this
  have hk₁ : Integrable (fun p => ∫ q, K p q ∂P₂) P₁ :=
    Integrable.of_bound hk₁m.aestronglyMeasurable M (by
      filter_upwards [hP₁] with p hp; rw [Real.norm_eq_abs]; exact hk₁b p hp)
  refine integral_le_of_two_point _ P₁ hP₁ lam c h0 h1 hm₁ hk₁ ?_
  intro α₁ hα₁ a₁ ha₁ b₁ hb₁ hmix₁
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hsecInt a₁ ha₁).const_mul _) ((hsecInt b₁ hb₁).const_mul _)]
  refine integral_le_of_two_point _ P₂ hP₂ lam c h0 h1 hm₂
    (((hsecInt a₁ ha₁).const_mul _).add ((hsecInt b₁ hb₁).const_mul _)) ?_
  intro α₂ hα₂ a₂ ha₂ b₂ hb₂ hmix₂
  have := hc α₁ hα₁ a₁ ha₁ b₁ hb₁ α₂ hα₂ a₂ ha₂ b₂ hb₂ hmix₁ hmix₂
  linarith



noncomputable def Wt (lam a b : ℝ) : ℝ := a * b / lam + (1 - a) * (1 - b) / (1 - lam)
noncomputable def qB (lam a b : ℝ) : ℝ := (a * b / lam) / Wt lam a b

/-- the kernel of the two-point program -/
noncomputable def Kf (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam x y : ℝ) : ℝ :=
  Wt lam x y * (f (θ₁ + (θ₂ - θ₁) * x) (θ₁ + (θ₂ - θ₁) * y) - (θ₁ + (θ₂ - θ₁) * qB lam x y)) ^ 2

lemma term_eq (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (c₁ x₁ c₂ x₂ : ℝ) :
    ((1 - lam) * (c₁ * (1 - x₁) / (1 - lam)) * (c₂ * (1 - x₂) / (1 - lam))
        + lam * (c₁ * x₁ / lam) * (c₂ * x₂ / lam)) *
      (f (wavg ((1 - lam) * (c₁ * (1 - x₁) / (1 - lam))) (lam * (c₁ * x₁ / lam)) θ₁ θ₂)
          (wavg ((1 - lam) * (c₂ * (1 - x₂) / (1 - lam))) (lam * (c₂ * x₂ / lam)) θ₁ θ₂)
        - wavg ((1 - lam) * (c₁ * (1 - x₁) / (1 - lam)) * (c₂ * (1 - x₂) / (1 - lam)))
            (lam * (c₁ * x₁ / lam) * (c₂ * x₂ / lam)) θ₁ θ₂) ^ 2
      = c₁ * c₂ * Kf f θ₁ θ₂ lam x₁ x₂ := by
  have hl : (1 - lam) ≠ 0 := by linarith
  have hl' : lam ≠ 0 := hl0.ne'
  have hw : (1 - lam) * (c₁ * (1 - x₁) / (1 - lam)) * (c₂ * (1 - x₂) / (1 - lam))
        + lam * (c₁ * x₁ / lam) * (c₂ * x₂ / lam) = c₁ * c₂ * Wt lam x₁ x₂ := by
    unfold Wt; field_simp; ring
  rw [hw]
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp
  by_cases hc₂ : c₂ = 0
  · subst hc₂; simp
  have e1 : wavg ((1 - lam) * (c₁ * (1 - x₁) / (1 - lam))) (lam * (c₁ * x₁ / lam)) θ₁ θ₂
      = θ₁ + (θ₂ - θ₁) * x₁ := by
    unfold wavg
    rw [show (1 - lam) * (c₁ * (1 - x₁) / (1 - lam)) + lam * (c₁ * x₁ / lam) = c₁ by field_simp; ring]
    field_simp; ring
  have e2 : wavg ((1 - lam) * (c₂ * (1 - x₂) / (1 - lam))) (lam * (c₂ * x₂ / lam)) θ₁ θ₂
      = θ₁ + (θ₂ - θ₁) * x₂ := by
    unfold wavg
    rw [show (1 - lam) * (c₂ * (1 - x₂) / (1 - lam)) + lam * (c₂ * x₂ / lam) = c₂ by field_simp; ring]
    field_simp; ring
  rw [e1, e2]
  by_cases hW : Wt lam x₁ x₂ = 0
  · unfold Kf; rw [hW]; simp
  have e3 : wavg ((1 - lam) * (c₁ * (1 - x₁) / (1 - lam)) * (c₂ * (1 - x₂) / (1 - lam)))
      (lam * (c₁ * x₁ / lam) * (c₂ * x₂ / lam)) θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * qB lam x₁ x₂ := by
    unfold wavg
    rw [hw]
    unfold qB
    have hc12 : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
    field_simp
    unfold Wt at hW ⊢
    field_simp at hW ⊢
    ring
  rw [e3]; unfold Kf; ring

lemma binRegret_eq_twoPoint (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (α₁ a₁ b₁ α₂ a₂ b₂ : ℝ) (hm₁ : α₁ * a₁ + (1 - α₁) * b₁ = lam)
    (hm₂ : α₂ * a₂ + (1 - α₂) * b₂ = lam) :
    binRegret f θ₁ θ₂ lam ((1 - α₁) * (1 - b₁) / (1 - lam)) ((1 - α₁) * b₁ / lam)
        ((1 - α₂) * (1 - b₂) / (1 - lam)) ((1 - α₂) * b₂ / lam)
      = α₁ * (α₂ * Kf f θ₁ θ₂ lam a₁ a₂ + (1 - α₂) * Kf f θ₁ θ₂ lam a₁ b₂)
        + (1 - α₁) * (α₂ * Kf f θ₁ θ₂ lam b₁ a₂ + (1 - α₂) * Kf f θ₁ θ₂ lam b₁ b₂) := by
  have hl : (1 - lam) ≠ 0 := by linarith
  have hl' : lam ≠ 0 := hl0.ne'
  have u1 : 1 - (1 - α₁) * (1 - b₁) / (1 - lam) = α₁ * (1 - a₁) / (1 - lam) := by
    field_simp; linarith
  have u2 : 1 - (1 - α₂) * (1 - b₂) / (1 - lam) = α₂ * (1 - a₂) / (1 - lam) := by
    field_simp; linarith
  have v1 : 1 - (1 - α₁) * b₁ / lam = α₁ * a₁ / lam := by field_simp; linarith
  have v2 : 1 - (1 - α₂) * b₂ / lam = α₂ * a₂ / lam := by field_simp; linarith
  simp only [binRegret, Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false, u1, u2, v1, v2]
  rw [term_eq f θ₁ θ₂ lam hl0 hl1, term_eq f θ₁ θ₂ lam hl0 hl1, term_eq f θ₁ θ₂ lam hl0 hl1,
    term_eq f θ₁ θ₂ lam hl0 hl1]
  ring



namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])

/-- the posterior of expert 1 factors through `s₁` -/
lemma exists_post₁ : ∃ φ : I.S₁ → ℝ, Measurable φ ∧ (∀ s, φ s ∈ Icc (0:ℝ) 1) ∧
    condExp I.sigma₁ I.law I.highInd =ᵐ[I.law] fun p => φ p.2.1 := by
  have hsm : StronglyMeasurable[I.sigma₁] (condExp I.sigma₁ I.law I.highInd) :=
    stronglyMeasurable_condExp
  obtain ⟨ψ, hψ, hψeq⟩ := hsm.exists_eq_measurable_comp
  refine ⟨fun s => max 0 (min 1 (ψ s)), (measurable_const.max (measurable_const.min hψ.measurable)),
    fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  filter_upwards [I.condExp_mem_Icc I.sigma₁ I.sigma₁_le I.highInd I.measurable_highInd
    I.highInd_mem] with p hp
  have : condExp I.sigma₁ I.law I.highInd p = ψ p.2.1 := congrFun hψeq p
  rw [this] at hp ⊢
  simp [min_eq_right hp.2, max_eq_right hp.1]

lemma exists_post₂ : ∃ φ : I.S₂ → ℝ, Measurable φ ∧ (∀ s, φ s ∈ Icc (0:ℝ) 1) ∧
    condExp I.sigma₂ I.law I.highInd =ᵐ[I.law] fun p => φ p.2.2 := by
  have hsm : StronglyMeasurable[I.sigma₂] (condExp I.sigma₂ I.law I.highInd) :=
    stronglyMeasurable_condExp
  obtain ⟨ψ, hψ, hψeq⟩ := hsm.exists_eq_measurable_comp
  refine ⟨fun s => max 0 (min 1 (ψ s)), (measurable_const.max (measurable_const.min hψ.measurable)),
    fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  filter_upwards [I.condExp_mem_Icc I.sigma₂ I.sigma₂_le I.highInd I.measurable_highInd
    I.highInd_mem] with p hp
  have : condExp I.sigma₂ I.law I.highInd p = ψ p.2.2 := congrFun hψeq p
  rw [this] at hp ⊢
  simp [min_eq_right hp.2, max_eq_right hp.1]

/-- marginal law of `s₁` -/
noncomputable def nu₁ : Measure I.S₁ := I.law.map (fun p => p.2.1)
noncomputable def nu₂ : Measure I.S₂ := I.law.map (fun p => p.2.2)

instance : IsProbabilityMeasure I.nu₁ := Measure.isProbabilityMeasure_map (measurable_fst.comp measurable_snd).aemeasurable
instance : IsProbabilityMeasure I.nu₂ := Measure.isProbabilityMeasure_map (measurable_snd.comp measurable_snd).aemeasurable

lemma setIntegral_highInd (E : Set (Bool × I.S₁ × I.S₂)) (hE : MeasurableSet E) :
    ∫ p in E, I.highInd p ∂I.law = I.law.real (I.highSet ∩ E) := by
  rw [highInd_eq, integral_indicator_one I.measurableSet_highSet,
    measureReal_restrict_apply I.measurableSet_highSet]

lemma real_true_A_univ (φ : I.S₁ → ℝ) (hφ : Measurable φ)
    (he : condExp I.sigma₁ I.law I.highInd =ᵐ[I.law] fun p => φ p.2.1)
    (A : Set I.S₁) (hA : MeasurableSet A) :
    I.law.real ({true} ×ˢ A ×ˢ univ) = ∫ s in A, φ s ∂I.nu₁ := by
  have hE : MeasurableSet ((fun p : Bool × I.S₁ × I.S₂ => p.2.1) ⁻¹' A) :=
    (measurable_fst.comp measurable_snd) hA
  have hset : ({true} ×ˢ A ×ˢ univ : Set (Bool × I.S₁ × I.S₂))
      = I.highSet ∩ (fun p : Bool × I.S₁ × I.S₂ => p.2.1) ⁻¹' A := by
    ext ⟨b, s₁, s₂⟩; simp [highSet]
  rw [hset, ← I.setIntegral_highInd _ hE,
    ← setIntegral_condExp I.sigma₁_le I.integrable_highInd ⟨A, hA, rfl⟩,
    setIntegral_congr_ae hE (he.mono fun p hp _ => hp), nu₁,
    setIntegral_map (g := fun p : Bool × I.S₁ × I.S₂ => p.2.1) hA hφ.aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable]

lemma real_true_univ_A (φ : I.S₂ → ℝ) (hφ : Measurable φ)
    (he : condExp I.sigma₂ I.law I.highInd =ᵐ[I.law] fun p => φ p.2.2)
    (A : Set I.S₂) (hA : MeasurableSet A) :
    I.law.real ({true} ×ˢ univ ×ˢ A) = ∫ s in A, φ s ∂I.nu₂ := by
  have hE : MeasurableSet ((fun p : Bool × I.S₁ × I.S₂ => p.2.2) ⁻¹' A) :=
    (measurable_snd.comp measurable_snd) hA
  have hset : ({true} ×ˢ univ ×ˢ A : Set (Bool × I.S₁ × I.S₂))
      = I.highSet ∩ (fun p : Bool × I.S₁ × I.S₂ => p.2.2) ⁻¹' A := by
    ext ⟨b, s₁, s₂⟩; simp [highSet]
  rw [hset, ← I.setIntegral_highInd _ hE,
    ← setIntegral_condExp I.sigma₂_le I.integrable_highInd ⟨A, hA, rfl⟩,
    setIntegral_congr_ae hE (he.mono fun p hp _ => hp), nu₂,
    setIntegral_map (g := fun p : Bool × I.S₁ × I.S₂ => p.2.2) hA hφ.aestronglyMeasurable
      (measurable_snd.comp measurable_snd).aemeasurable]


end Instance

lemma measure_eq_of_rect {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m μ : Measure (α × β)) [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → m.real (A ×ˢ B) = μ.real (A ×ˢ B)) : m = μ := by
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h A B hA hB)
  · have := h univ univ MeasurableSet.univ MeasurableSet.univ
    rw [univ_prod_univ] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- real measure of a withDensity of a bounded nonnegative product density on a rectangle -/
lemma withDensity_prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (g₁ : α → ℝ) (g₂ : β → ℝ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h₁ : ∀ x, g₁ x ∈ Icc (0:ℝ) 1) (h₂ : ∀ x, g₂ x ∈ Icc (0:ℝ) 1) (c : ℝ) (hc : 0 < c)
    (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((ν₁.prod ν₂).withDensity (fun s => ENNReal.ofReal (g₁ s.1 * g₂ s.2 / c))).real (A ×ˢ B)
      = (∫ x in A, g₁ x ∂ν₁) * (∫ y in B, g₂ y ∂ν₂) / c := by
  have hint : Integrable (fun s : α × β => g₁ s.1 * g₂ s.2 / c) (ν₁.prod ν₂) := by
    refine Integrable.of_bound (((hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)).div_const c
      |>.aestronglyMeasurable) (1 / c) (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (h₁ _).1 (h₂ _).1) hc.le)]
    exact div_le_div_of_nonneg_right (by nlinarith [(h₁ s.1).1, (h₁ s.1).2, (h₂ s.2).1, (h₂ s.2).2])
      hc.le
  rw [measureReal_def, withDensity_apply _ (hA.prod hB),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall fun s => div_nonneg (mul_nonneg (h₁ _).1 (h₂ _).1) hc.le),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hA.prod hB)
      fun s _ => div_nonneg (mul_nonneg (h₁ _).1 (h₂ _).1) hc.le)]
  simp_rw [div_eq_mul_inv, mul_assoc]
  exact (setIntegral_prod_mul g₁ (fun y => g₂ y * c⁻¹) A B).trans (by rw [integral_mul_const])


namespace Instance
variable (I : Instance.{u})

/-- the prior probability of the high state -/
noncomputable def lamI : ℝ := I.law.real I.highSet

lemma lamI_mem : I.lamI ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

lemma ci_real (hCI : I.IsCI) (b : Bool) (A : Set I.S₁) (B : Set I.S₂) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    I.law.real ({b} ×ˢ A ×ˢ B) * I.law.real ({b} ×ˢ univ ×ˢ univ)
      = I.law.real ({b} ×ˢ A ×ˢ univ) * I.law.real ({b} ×ˢ univ ×ˢ B) := by
  have := congrArg ENNReal.toReal (hCI b A B hA hB)
  simpa only [ENNReal.toReal_mul, measureReal_def] using this

lemma real_true_univ_univ : I.law.real ({true} ×ˢ univ ×ˢ univ) = I.lamI := by
  rw [lamI]; congr 1; ext ⟨b, s₁, s₂⟩; simp [highSet]

lemma real_false_univ_univ : I.law.real ({false} ×ˢ univ ×ˢ univ) = 1 - I.lamI := by
  have h : ({false} ×ˢ univ ×ˢ univ : Set (Bool × I.S₁ × I.S₂)) = I.highSetᶜ := by
    ext ⟨b, s₁, s₂⟩; simp [highSet]
  rw [h, measureReal_compl I.measurableSet_highSet, probReal_univ, lamI]

lemma real_univ_A_univ (A : Set I.S₁) (hA : MeasurableSet A) :
    I.law.real (univ ×ˢ A ×ˢ univ) = I.nu₁.real A := by
  rw [nu₁, measureReal_def, measureReal_def,
    Measure.map_apply (f := fun p : Bool × I.S₁ × I.S₂ => p.2.1) (measurable_fst.comp measurable_snd) hA]
  congr 2; ext ⟨b, s₁, s₂⟩; simp

lemma real_univ_univ_A (A : Set I.S₂) (hA : MeasurableSet A) :
    I.law.real (univ ×ˢ univ ×ˢ A) = I.nu₂.real A := by
  rw [nu₂, measureReal_def, measureReal_def,
    Measure.map_apply (f := fun p : Bool × I.S₁ × I.S₂ => p.2.2) (measurable_snd.comp measurable_snd) hA]
  congr 2; ext ⟨b, s₁, s₂⟩; simp

lemma real_split₁ (A : Set I.S₁) (hA : MeasurableSet A) :
    I.law.real ({false} ×ˢ A ×ˢ univ) = I.nu₁.real A - I.law.real ({true} ×ˢ A ×ˢ univ) := by
  rw [← I.real_univ_A_univ A hA, eq_sub_iff_add_eq,
    ← measureReal_union (s₁ := {false} ×ˢ A ×ˢ univ)]
  · congr 1; ext ⟨b, s₁, s₂⟩; cases b <;> simp
  · rw [Set.disjoint_left]; rintro ⟨b, s₁, s₂⟩ h1 h2; simp at h1 h2; rw [h1.1] at h2; simp at h2
  · exact (measurableSet_singleton true).prod (hA.prod MeasurableSet.univ)

lemma real_split₂ (A : Set I.S₂) (hA : MeasurableSet A) :
    I.law.real ({false} ×ˢ univ ×ˢ A) = I.nu₂.real A - I.law.real ({true} ×ˢ univ ×ˢ A) := by
  rw [← I.real_univ_univ_A A hA, eq_sub_iff_add_eq,
    ← measureReal_union (s₁ := {false} ×ˢ univ ×ˢ A)]
  · congr 1; ext ⟨b, s₁, s₂⟩; cases b <;> simp
  · rw [Set.disjoint_left]; rintro ⟨b, s₁, s₂⟩ h1 h2; simp at h1 h2; rw [h1.1] at h2; simp at h2
  · exact (measurableSet_singleton true).prod (MeasurableSet.univ.prod hA)

lemma setIntegral_one_sub {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (g : α → ℝ) (hg : Measurable g) (h : ∀ x, g x ∈ Icc (0:ℝ) 1) (A : Set α) :
    ∫ x in A, (1 - g x) ∂ν = ν.real A - ∫ x in A, g x ∂ν := by
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h x).1, (h x).2])
  rw [integral_sub (integrable_const _).integrableOn hgi.integrableOn, setIntegral_const]
  simp

section dens
variable {I}
variable {φ₁ : I.S₁ → ℝ} {φ₂ : I.S₂ → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
  (h₁ : ∀ s, φ₁ s ∈ Icc (0:ℝ) 1) (h₂ : ∀ s, φ₂ s ∈ Icc (0:ℝ) 1)
  (he₁ : condExp I.sigma₁ I.law I.highInd =ᵐ[I.law] fun p => φ₁ p.2.1)
  (he₂ : condExp I.sigma₂ I.law I.highInd =ᵐ[I.law] fun p => φ₂ p.2.2)
include hφ₁ hφ₂ h₁ h₂ he₁ he₂

lemma isFinite_dens (g₁ : I.S₁ → ℝ) (g₂ : I.S₂ → ℝ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hb₁ : ∀ s, g₁ s ∈ Icc (0:ℝ) 1) (hb₂ : ∀ s, g₂ s ∈ Icc (0:ℝ) 1) (c : ℝ) (hc : 0 < c) :
    IsFiniteMeasure ((I.nu₁.prod I.nu₂).withDensity (fun s => ENNReal.ofReal (g₁ s.1 * g₂ s.2 / c))) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  refine (Integrable.of_bound (f := fun s : I.S₁ × I.S₂ => g₁ s.1 * g₂ s.2 / c) (((hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)).div_const c
      |>.aestronglyMeasurable) (1 / c) (Filter.Eventually.of_forall fun s => ?_)).hasFiniteIntegral
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hb₁ _).1 (hb₂ _).1) hc.le)]
  exact div_le_div_of_nonneg_right (by nlinarith [(hb₁ s.1).1, (hb₁ s.1).2, (hb₂ s.2).1, (hb₂ s.2).2])
    hc.le

/-- On the high state, the signal pair has density `φ₁ φ₂ / λ` w.r.t. `ν₁ ⊗ ν₂`. -/
lemma map_high_eq (hCI : I.IsCI) (hlam : 0 < I.lamI) :
    (I.law.restrict I.highSet).map (fun p => p.2)
      = (I.nu₁.prod I.nu₂).withDensity (fun s => ENNReal.ofReal (φ₁ s.1 * φ₂ s.2 / I.lamI)) := by
  haveI := isFinite_dens hφ₁ hφ₂ h₁ h₂ he₁ he₂ φ₁ φ₂ hφ₁ hφ₂ h₁ h₂ _ hlam
  refine measure_eq_of_rect _ _ fun A B hA hB => ?_
  rw [withDensity_prod_real _ _ _ _ hφ₁ hφ₂ h₁ h₂ _ hlam A B hA hB,
    ← I.real_true_A_univ φ₁ hφ₁ he₁ A hA, ← I.real_true_univ_A φ₂ hφ₂ he₂ B hB,
    measureReal_def, Measure.map_apply measurable_snd (hA.prod hB),
    Measure.restrict_apply (measurable_snd (hA.prod hB))]
  have hset : (fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' (A ×ˢ B) ∩ I.highSet = {true} ×ˢ A ×ˢ B := by
    ext ⟨b, s₁, s₂⟩; simp [highSet]; tauto
  rw [hset, ← measureReal_def, eq_div_iff hlam.ne', ← I.real_true_univ_univ]
  exact I.ci_real hCI true A B hA hB

/-- On the low state, the signal pair has density `(1-φ₁)(1-φ₂)/(1-λ)`. -/
lemma map_low_eq (hCI : I.IsCI) (hlam : I.lamI < 1) :
    (I.law.restrict I.highSetᶜ).map (fun p => p.2)
      = (I.nu₁.prod I.nu₂).withDensity
          (fun s => ENNReal.ofReal ((1 - φ₁ s.1) * (1 - φ₂ s.2) / (1 - I.lamI))) := by
  have hl : 0 < 1 - I.lamI := by linarith
  have hb₁ : ∀ s, 1 - φ₁ s ∈ Icc (0:ℝ) 1 := fun s => ⟨by linarith [(h₁ s).2], by linarith [(h₁ s).1]⟩
  have hb₂ : ∀ s, 1 - φ₂ s ∈ Icc (0:ℝ) 1 := fun s => ⟨by linarith [(h₂ s).2], by linarith [(h₂ s).1]⟩
  haveI := isFinite_dens hφ₁ hφ₂ h₁ h₂ he₁ he₂ (fun s => 1 - φ₁ s) (fun s => 1 - φ₂ s)
    (measurable_const.sub hφ₁) (measurable_const.sub hφ₂) hb₁ hb₂ _ hl
  refine measure_eq_of_rect _ _ fun A B hA hB => ?_
  rw [withDensity_prod_real _ _ (fun s => 1 - φ₁ s) (fun s => 1 - φ₂ s)
    (measurable_const.sub hφ₁) (measurable_const.sub hφ₂) hb₁ hb₂ _ hl A B hA hB,
    setIntegral_one_sub _ φ₁ hφ₁ h₁, setIntegral_one_sub _ φ₂ hφ₂ h₂,
    ← I.real_true_A_univ φ₁ hφ₁ he₁ A hA, ← I.real_true_univ_A φ₂ hφ₂ he₂ B hB,
    ← I.real_split₁ A hA, ← I.real_split₂ B hB,
    measureReal_def, Measure.map_apply measurable_snd (hA.prod hB),
    Measure.restrict_apply (measurable_snd (hA.prod hB))]
  have hset : (fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' (A ×ˢ B) ∩ I.highSetᶜ = {false} ×ˢ A ×ˢ B := by
    ext ⟨b, s₁, s₂⟩; simp [highSet]; tauto
  rw [hset, ← measureReal_def, eq_div_iff hl.ne', ← I.real_false_univ_univ]
  exact I.ci_real hCI false A B hA hB


lemma setIntegral_high (hCI : I.IsCI) (hlam : 0 < I.lamI) (G : I.S₁ × I.S₂ → ℝ) (hG : Measurable G) :
    ∫ p in I.highSet, G p.2 ∂I.law
      = ∫ s, (φ₁ s.1 * φ₂ s.2 / I.lamI) * G s ∂(I.nu₁.prod I.nu₂) := by
  rw [← integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,
    map_high_eq hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (h₁ _).1 (h₂ _).1) hlam.le), smul_eq_mul]

lemma setIntegral_low (hCI : I.IsCI) (hlam : I.lamI < 1) (G : I.S₁ × I.S₂ → ℝ) (hG : Measurable G) :
    ∫ p in I.highSetᶜ, G p.2 ∂I.law
      = ∫ s, ((1 - φ₁ s.1) * (1 - φ₂ s.2) / (1 - I.lamI)) * G s ∂(I.nu₁.prod I.nu₂) := by
  rw [← integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,
    map_low_eq hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext s
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by linarith [(h₁ s.1).2])
    (by linarith [(h₂ s.2).2])) (by linarith)), smul_eq_mul]


lemma integral_split (hCI : I.IsCI) (hlam0 : 0 < I.lamI) (hlam1 : I.lamI < 1)
    (G : I.S₁ × I.S₂ → ℝ) (hG : Measurable G) (C : ℝ) (hGb : ∀ s, |G s| ≤ C) :
    ∫ p, G p.2 ∂I.law = ∫ s, Wt I.lamI (φ₁ s.1) (φ₂ s.2) * G s ∂(I.nu₁.prod I.nu₂) := by
  have hGi : Integrable (fun p : Bool × I.S₁ × I.S₂ => G p.2) I.law :=
    Integrable.of_bound (hG.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb _)
  have hint : ∀ (d : I.S₁ × I.S₂ → ℝ), Measurable d → (∀ s, |d s| ≤ 1 / I.lamI + 1 / (1 - I.lamI)) →
      Integrable (fun s => d s * G s) (I.nu₁.prod I.nu₂) := fun d hd hdb =>
    Integrable.of_bound (hd.mul hG).aestronglyMeasurable ((1 / I.lamI + 1 / (1 - I.lamI)) * C)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdb s) (hGb s) (abs_nonneg _) (by positivity))
  have hl : 0 < 1 - I.lamI := by linarith
  have bT : ∀ s : I.S₁ × I.S₂, |φ₁ s.1 * φ₂ s.2 / I.lamI| ≤ 1 / I.lamI + 1 / (1 - I.lamI) := by
    intro s
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (h₁ _).1 (h₂ _).1) hlam0.le)]
    have : φ₁ s.1 * φ₂ s.2 / I.lamI ≤ 1 / I.lamI :=
      div_le_div_of_nonneg_right (by nlinarith [(h₁ s.1).1, (h₁ s.1).2, (h₂ s.2).1, (h₂ s.2).2]) hlam0.le
    have : 0 ≤ 1 / (1 - I.lamI) := by positivity
    linarith
  have bF : ∀ s : I.S₁ × I.S₂, |(1 - φ₁ s.1) * (1 - φ₂ s.2) / (1 - I.lamI)|
      ≤ 1 / I.lamI + 1 / (1 - I.lamI) := by
    intro s
    have a1 := h₁ s.1; have a2 := h₂ s.2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [a1.2]) (by linarith [a2.2])) hl.le)]
    have : (1 - φ₁ s.1) * (1 - φ₂ s.2) / (1 - I.lamI) ≤ 1 / (1 - I.lamI) :=
      div_le_div_of_nonneg_right (by nlinarith [a1.1, a1.2, a2.1, a2.2]) hl.le
    have : 0 ≤ 1 / I.lamI := by positivity
    linarith
  rw [← integral_add_compl I.measurableSet_highSet hGi,
    setIntegral_high hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam0 G hG,
    setIntegral_low hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam1 G hG,
    ← integral_add (hint _ (by fun_prop) bT) (hint _ (by fun_prop) bF)]
  congr 1; funext s; unfold Wt; ring



omit hφ₁ hφ₂ h₁ h₂ he₁ he₂ in
lemma Wt_nonneg {lam a b : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : 0 ≤ Wt lam a b := by
  unfold Wt
  have : 0 ≤ a * b / lam := div_nonneg (mul_nonneg ha.1 hb.1) hl0.le
  have : 0 ≤ (1 - a) * (1 - b) / (1 - lam) :=
    div_nonneg (mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])) (by linarith)
  linarith

omit hφ₁ hφ₂ h₁ h₂ he₁ he₂ in
lemma Wt_mul_qB {lam a b : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : Wt lam a b * qB lam a b = a * b / lam := by
  unfold qB
  by_cases hW : Wt lam a b = 0
  · rw [hW]; unfold Wt at hW
    have h1 : 0 ≤ a * b / lam := div_nonneg (mul_nonneg ha.1 hb.1) hl0.le
    have h2 : 0 ≤ (1 - a) * (1 - b) / (1 - lam) :=
      div_nonneg (mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])) (by linarith)
    simp; linarith
  · field_simp

omit hφ₁ hφ₂ h₁ h₂ he₁ he₂ in
lemma qB_mem {lam a b : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : qB lam a b ∈ Icc (0:ℝ) 1 := by
  unfold qB
  have h1 : 0 ≤ a * b / lam := div_nonneg (mul_nonneg ha.1 hb.1) hl0.le
  have h2 : 0 ≤ (1 - a) * (1 - b) / (1 - lam) :=
    div_nonneg (mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])) (by linarith)
  refine ⟨div_nonneg h1 (by unfold Wt; linarith), ?_⟩
  by_cases hW : Wt lam a b = 0
  · rw [hW]; simp
  · rw [div_le_one (lt_of_le_of_ne (by unfold Wt; linarith) (Ne.symm hW))]; unfold Wt; linarith

omit hφ₁ hφ₂ h₁ h₂ he₁ he₂ in
lemma measurable_qB (lam : ℝ) : Measurable (fun s : ℝ × ℝ => qB lam s.1 s.2) := by
  unfold qB Wt; fun_prop

lemma bayes_post (hCI : I.IsCI) (hlam0 : 0 < I.lamI) (hlam1 : I.lamI < 1) :
    condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] fun p => qB I.lamI (φ₁ p.2.1) (φ₂ p.2.2) := by
  have hqm : Measurable (fun s : I.S₁ × I.S₂ => qB I.lamI (φ₁ s.1) (φ₂ s.2)) :=
    (measurable_qB I.lamI).comp ((hφ₁.comp measurable_fst).prodMk (hφ₂.comp measurable_snd))
  have hqb : ∀ s : I.S₁ × I.S₂, qB I.lamI (φ₁ s.1) (φ₂ s.2) ∈ Icc (0:ℝ) 1 := fun s =>
    qB_mem hlam0 hlam1 (h₁ _) (h₂ _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq I.sigma₁₂_le I.integrable_highInd
    (fun t _ _ => ?_) ?_ ?_).symm
  · exact (Integrable.of_bound (f := fun p : Bool × I.S₁ × I.S₂ => qB I.lamI (φ₁ p.2.1) (φ₂ p.2.2))
      (hqm.comp measurable_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hqb p.2).1, (hqb p.2).2])).integrableOn
  · rintro _ ⟨E, hE, rfl⟩ -
    have hE' : MeasurableSet ((fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' E) := measurable_snd hE
    -- left side
    have hL : ∫ p in (fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' E, qB I.lamI (φ₁ p.2.1) (φ₂ p.2.2) ∂I.law
        = ∫ p, E.indicator (fun s => qB I.lamI (φ₁ s.1) (φ₂ s.2)) p.2 ∂I.law := by
      rw [← integral_indicator hE']; rfl
    have hR : ∫ p in (fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' E, I.highInd p ∂I.law
        = ∫ p in I.highSet, E.indicator (fun _ => (1:ℝ)) p.2 ∂I.law := by
      rw [I.setIntegral_highInd _ hE']
      have : ∫ p in I.highSet, E.indicator (fun _ => (1:ℝ)) p.2 ∂I.law
          = ∫ p in I.highSet, ((fun p : Bool × I.S₁ × I.S₂ => p.2) ⁻¹' E).indicator 1 p ∂I.law := rfl
      rw [this, integral_indicator_one hE', measureReal_restrict_apply hE', inter_comm]
    rw [hL, hR,
      integral_split hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam0 hlam1 _ (hqm.indicator hE) 1 (fun s => by
        by_cases hs : s ∈ E
        · rw [indicator_of_mem hs, abs_le]; constructor <;> linarith [(hqb s).1, (hqb s).2]
        · rw [indicator_of_notMem hs]; simp),
      setIntegral_high hφ₁ hφ₂ h₁ h₂ he₁ he₂ hCI hlam0 _ (measurable_const.indicator hE)]
    congr 1; funext s
    by_cases hs : s ∈ E
    · rw [indicator_of_mem hs, indicator_of_mem hs, Wt_mul_qB hlam0 hlam1 (h₁ _) (h₂ _)]; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]; ring
  · have hs : Measurable[I.sigma₁₂] (fun p : Bool × I.S₁ × I.S₂ => p.2) :=
      measurable_iff_comap_le.2 le_rfl
    exact (hqm.comp hs).stronglyMeasurable.aestronglyMeasurable

end dens
end Instance
lemma outcomeLoss_sub (y b t : ℝ) :
    outcomeLoss y t - outcomeLoss b t = (y - b) ^ 2 + 2 * ((y - b) * (b - t)) := by
  unfold outcomeLoss; ring

theorem lemma_2_1' (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law := by
  set Y : Bool × I.S₁ × I.S₂ → ℝ := fun p => f (I.report₁ p) (I.report₂ p) with hY
  have hr1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₁ I.sigma₁_le
  have hr2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₂ I.sigma₂_le
  have hB : ∀ᵐ p ∂I.law, I.bayes p ∈ Set.Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₁₂ I.sigma₁₂_le
  -- measurability w.r.t. σ(s₁,s₂)
  have hr1m : StronglyMeasurable[I.sigma₁₂] I.report₁ :=
    (stronglyMeasurable_condExp (m := I.sigma₁) (μ := I.law) (f := I.theta)).mono I.sigma₁_le_sigma₁₂
  have hr2m : StronglyMeasurable[I.sigma₁₂] I.report₂ :=
    (stronglyMeasurable_condExp (m := I.sigma₂) (μ := I.law) (f := I.theta)).mono I.sigma₂_le_sigma₁₂
  have hBm : StronglyMeasurable[I.sigma₁₂] I.bayes := stronglyMeasurable_condExp
  have hYm : StronglyMeasurable[I.sigma₁₂] Y :=
    (hfm.comp (hr1m.measurable.prodMk hr2m.measurable)).stronglyMeasurable
  have hDm : StronglyMeasurable[I.sigma₁₂] (fun p => Y p - I.bayes p) := hYm.sub hBm
  have hYb : ∀ᵐ p ∂I.law, Y p ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hr1, hr2] with p h1 h2 using hf _ h1 _ h2
  -- integrability
  have bnd : ∀ {g : Bool × I.S₁ × I.S₂ → ℝ}, StronglyMeasurable[I.sigma₁₂] g →
      ∀ C : ℝ, (∀ᵐ p ∂I.law, ‖g p‖ ≤ C) → Integrable g I.law := fun hg C hC =>
    Integrable.of_bound (hg.mono I.sigma₁₂_le).aestronglyMeasurable C hC
  have hDint : Integrable (fun p => Y p - I.bayes p) I.law := bnd hDm 1 (by
    filter_upwards [hYb, hB] with p h1 h2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hθint := I.integrable_theta
  have hDθ : Integrable ((fun p => Y p - I.bayes p) * I.theta) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
      I.measurable_theta.aestronglyMeasurable) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    have h3 := I.theta_mem p
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : |I.theta p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.theta p)]
  -- the cross term vanishes
  have hcross : ∫ p, (Y p - I.bayes p) * (I.bayes p - I.theta p) ∂I.law = 0 := by
    have e : condExp I.sigma₁₂ I.law ((fun p => Y p - I.bayes p) * I.theta)
        =ᵐ[I.law] (fun p => Y p - I.bayes p) * I.bayes :=
      condExp_mul_of_aestronglyMeasurable_left hDm.aestronglyMeasurable hDθ hθint
    have i1 := integral_condExp (m := I.sigma₁₂) (μ := I.law)
      (f := (fun p => Y p - I.bayes p) * I.theta) I.sigma₁₂_le
    rw [integral_congr_ae e] at i1
    have hDB : Integrable ((fun p => Y p - I.bayes p) * I.bayes) I.law := by
      refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
        (hBm.mono I.sigma₁₂_le).aestronglyMeasurable) 1 ?_
      filter_upwards [hYb, hB] with p h1 h2
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have : |I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
      nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.bayes p)]
    simp only [mul_sub]
    have := integral_sub hDB hDθ
    simp only [Pi.mul_apply] at this i1
    rw [this, i1, sub_self]
  unfold regret
  simp_rw [outcomeLoss_sub]
  have hsq : Integrable (fun p => (Y p - I.bayes p) ^ 2) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.pow 2) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hc : Integrable (fun p => (Y p - I.bayes p) * (I.bayes p - I.theta p)) I.law := by
    refine Integrable.of_bound ((hDm.mono I.sigma₁₂_le).aestronglyMeasurable.mul
      ((hBm.mono I.sigma₁₂_le).aestronglyMeasurable.sub I.measurable_theta.aestronglyMeasurable)) 1 ?_
    filter_upwards [hYb, hB] with p h1 h2
    have h3 := I.theta_mem p
    rw [Real.norm_eq_abs, abs_mul]
    have : |Y p - I.bayes p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have : |I.bayes p - I.theta p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    nlinarith [abs_nonneg (Y p - I.bayes p), abs_nonneg (I.bayes p - I.theta p)]
  rw [integral_add hsq (hc.const_mul 2), integral_const_mul, hcross]
  simp [hY]


/-- integral over a product of a function of two pushed-forward coordinates -/
lemma integral_prod_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ₁ : α → ℝ) (φ₂ : β → ℝ) (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (h₁ : ∀ x, φ₁ x ∈ Icc (0:ℝ) 1) (h₂ : ∀ y, φ₂ y ∈ Icc (0:ℝ) 1)
    (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K)) (M : ℝ)
    (hKb : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |K a b| ≤ M) :
    ∫ s, K (φ₁ s.1) (φ₂ s.2) ∂(ν₁.prod ν₂) = ∫ a, ∫ b, K a b ∂(ν₂.map φ₂) ∂(ν₁.map φ₁) := by
  have hKφ : Measurable (fun s : α × β => K (φ₁ s.1) (φ₂ s.2)) :=
    hK.comp ((hφ₁.comp measurable_fst).prodMk (hφ₂.comp measurable_snd))
  have hint : Integrable (fun s : α × β => K (φ₁ s.1) (φ₂ s.2)) (ν₁.prod ν₂) :=
    Integrable.of_bound hKφ.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hKb _ (h₁ _) _ (h₂ _))
  rw [integral_prod _ hint]
  have hin : ∀ x, ∫ y, K (φ₁ x) (φ₂ y) ∂ν₂ = ∫ b, K (φ₁ x) b ∂(ν₂.map φ₂) := fun x =>
    (integral_map hφ₂.aemeasurable
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  simp_rw [hin]
  exact (integral_map hφ₁.aemeasurable
    (hK.stronglyMeasurable.integral_prod_right' (ν := ν₂.map φ₂)).aestronglyMeasurable).symm

namespace Instance
variable (I : Instance.{u})

lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]

lemma integral_highInd : ∫ p, I.highInd p ∂I.law = I.lamI := by
  rw [highInd_eq, integral_indicator_one I.measurableSet_highSet]; rfl

lemma theta₁_add_mem (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : I.θ₁ + (I.θ₂ - I.θ₁) * x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  constructor <;> nlinarith [hx.1, hx.2]

end Instance

namespace Instance
variable (I : Instance.{u})

lemma condExp_highInd_const (k : ℝ) (hk : I.highInd =ᵐ[I.law] fun _ => k)
    (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law] fun _ => I.θ₁ + (I.θ₂ - I.θ₁) * k := by
  have h1 := condExp_congr_ae (m := m) hk
  rw [condExp_const hm] at h1
  filter_upwards [I.condExp_theta m hm, h1] with p hp1 hp2
  rw [hp1, hp2]

lemma regret_of_const (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (k : ℝ) (hk : I.highInd =ᵐ[I.law] fun _ => k) :
    regret f I = (f (I.θ₁ + (I.θ₂ - I.θ₁) * k) (I.θ₁ + (I.θ₂ - I.θ₁) * k)
      - (I.θ₁ + (I.θ₂ - I.θ₁) * k)) ^ 2 := by
  rw [lemma_2_1' f hf hfm I]
  rw [integral_congr_ae (g := fun _ => (f (I.θ₁ + (I.θ₂ - I.θ₁) * k) (I.θ₁ + (I.θ₂ - I.θ₁) * k)
      - (I.θ₁ + (I.θ₂ - I.θ₁) * k)) ^ 2) (by
    filter_upwards [I.condExp_highInd_const k hk _ I.sigma₁_le,
      I.condExp_highInd_const k hk _ I.sigma₂_le,
      I.condExp_highInd_const k hk _ I.sigma₁₂_le] with p hp1 hp2 hp3
    rw [report₁, report₂, bayes, hp1, hp2, hp3])]
  simp

lemma highInd_ae_zero {I : Instance.{u}} (h : I.lamI = 0) : I.highInd =ᵐ[I.law] fun _ => (0:ℝ) := by
  have h0 : I.law I.highSet = 0 := by
    rw [lamI, measureReal_eq_zero_iff] at h; exact h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
  rw [highInd_eq, Set.indicator_of_notMem hp]

lemma highInd_ae_one {I : Instance.{u}} (h : I.lamI = 1) : I.highInd =ᵐ[I.law] fun _ => (1:ℝ) := by
  have h0 : I.law I.highSetᶜ = 0 := by
    have : I.law.real I.highSetᶜ = 0 := by
      rw [measureReal_compl I.measurableSet_highSet]; simp [lamI] at h; simp [h]
    rw [measureReal_eq_zero_iff] at this; exact this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
  simp only [Set.mem_compl_iff, not_not] at hp
  rw [highInd_eq, Set.indicator_of_mem hp]; rfl

end Instance


/-- 1D two-point reduction including the endpoints `lam ∈ {0, 1}`. -/
lemma integral_le_of_two_point' (k : ℝ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) (lam c : ℝ) (hl : lam ∈ Icc (0:ℝ) 1)
    (hmean : ∫ p, p ∂P = lam) (hk : Integrable k P)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∫ p, k p ∂P ≤ c := by
  have hid := integrable_id_of_mem_Icc P hP
  rcases eq_or_lt_of_le hl.1 with h0 | h0
  · have hz : (fun p : ℝ => p) =ᵐ[P] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hid).1 (by rw [hmean, ← h0])
      filter_upwards [hP] with p hp using hp.1
    have : ∫ p, k p ∂P = k 0 := by
      rw [integral_congr_ae (g := fun _ => k 0) (by filter_upwards [hz] with p hp; rw [show p = 0 from hp])]
      simp
    rw [this]
    have := hc 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ (by rw [← h0]; ring)
    linarith
  rcases eq_or_lt_of_le hl.2 with h1 | h1
  · have hi1 : Integrable (fun p : ℝ => 1 - p) P := (integrable_const 1).sub hid
    have hz : (fun p : ℝ => 1 - p) =ᵐ[P] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (f := fun p : ℝ => 1 - p) ?_ hi1).1 ?_
      · filter_upwards [hP] with p hp; show (0:ℝ) ≤ 1 - p; linarith [hp.2]
      · show ∫ p, (1 - p) ∂P = 0
        rw [integral_sub (integrable_const 1) hid, hmean, h1]; simp
    have : ∫ p, k p ∂P = k 1 := by
      rw [integral_congr_ae (g := fun _ => k 1) (by
        filter_upwards [hz] with p hp
        simp only [Pi.zero_apply] at hp
        rw [show p = 1 by linarith])]
      simp
    rw [this]
    have := hc 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ (by rw [h1]; ring)
    linarith
  exact integral_le_of_two_point k P hP lam c h0 h1 hmean hk hc

/-- Martingale two-point bound: if `E[Y | X] = X`, both `[0,1]`-valued, then `E[G(X,Y)] ≤ c` provided
every two-point split of every `y ∈ [0,1]` gives `G`-value at most `c`. -/
lemma integral_le_of_martingale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXm : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) (hYm : ∀ᵐ ω ∂μ, Y ω ∈ Icc (0:ℝ) 1)
    (hmart : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X)
    (G : ℝ → ℝ → ℝ) (hG : Measurable (Function.uncurry G)) (B : ℝ) (hGb : ∀ x y, |G x y| ≤ B) (c : ℝ)
    (hc : ∀ y ∈ Icc (0:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * G y a + (1 - α) * G y b ≤ c) :
    ∫ ω, G (X ω) (Y ω) ∂μ ≤ c := by
  set κ := ProbabilityTheory.condDistrib Y X μ with hκ
  have hYi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable 1 (by
    filter_upwards [hYm] with ω h; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  have hGXY : Integrable (fun ω => G (X ω) (Y ω)) μ :=
    Integrable.of_bound (hG.comp (hX.prodMk hY)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb _ _)
  -- mean of the conditional law
  have hmean : ∀ᵐ ω ∂μ, ∫ y, y ∂(κ (X ω)) = X ω := by
    filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hX hYi, hmart]
      with ω h1 h2
    rw [← h1, h2]
  -- support of the conditional law
  have hsupp : ∀ᵐ ω ∂μ, ∀ᵐ y ∂(κ (X ω)), y ∈ Icc (0:ℝ) 1 := by
    set S : Set ℝ := (Icc (0:ℝ) 1)ᶜ
    have hS : MeasurableSet S := measurableSet_Icc.compl
    have hind : StronglyMeasurable (S.indicator (1 : ℝ → ℝ)) :=
      (measurable_const.indicator hS).stronglyMeasurable
    have hint : Integrable (fun ω => S.indicator (1 : ℝ → ℝ) (Y ω)) μ :=
      Integrable.of_bound ((measurable_const.indicator hS).comp hY).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          by_cases h : Y ω ∈ S <;> simp [Set.indicator_apply, h])
    have hz : (fun ω => S.indicator (1 : ℝ → ℝ) (Y ω)) =ᵐ[μ] 0 := by
      filter_upwards [hYm] with ω h
      have : Y ω ∉ S := fun h' => h' h
      simp [Set.indicator_apply, this]
    have h0 := condExp_congr_ae (m := MeasurableSpace.comap X inferInstance) hz
    rw [condExp_zero] at h0
    filter_upwards [ProbabilityTheory.condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hind hint,
      h0] with ω h1 h2
    rw [h2] at h1
    have h3 : ∫ y, S.indicator (1 : ℝ → ℝ) y ∂(κ (X ω)) = (κ (X ω)).real S := by
      rw [integral_indicator_one hS]
    rw [h3] at h1
    have h4 : κ (X ω) S = 0 := (measureReal_eq_zero_iff).1 (by rw [← h1]; rfl)
    rw [ae_iff]
    have e : {a : ℝ | ¬ a ∈ Icc (0:ℝ) 1} = S := rfl
    rw [e]; exact h4
  -- conditional expectation of G(X,Y)
  have hce := ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib (μ := μ) hX hY.aemeasurable
    (f := fun p : ℝ × ℝ => G p.1 p.2) hG.stronglyMeasurable hGXY
  rw [← integral_condExp (m := MeasurableSpace.comap X inferInstance) hX.comap_le]
  calc ∫ ω, (μ[fun ω => G (X ω) (Y ω) | MeasurableSpace.comap X inferInstance]) ω ∂μ
      ≤ ∫ _, c ∂μ := by
        refine integral_mono_ae integrable_condExp (integrable_const c) ?_
        filter_upwards [hce, hmean, hsupp, hXm] with ω h1 h2 h3 h4
        rw [h1]
        refine integral_le_of_two_point' (fun y => G (X ω) y) (κ (X ω)) h3 (X ω) c h4 h2 ?_ ?_
        · exact Integrable.of_bound (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGb _ _)
        · intro α hα a ha b hb e
          exact hc (X ω) h4 α hα a ha b hb e
    _ = c := by simp


namespace Instance
variable (I : Instance.{u})

lemma report_mart (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂)
    (Z : Bool × I.S₁ × I.S₂ → ℝ) (hZ : Z =ᵐ[I.law] I.bayes) :
    I.law[Z | MeasurableSpace.comap (condExp m I.law I.theta) inferInstance]
      =ᵐ[I.law] condExp m I.law I.theta := by
  set R := condExp m I.law I.theta with hRdef
  have hm' : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  have hR : StronglyMeasurable[m] R := stronglyMeasurable_condExp
  have hc : MeasurableSpace.comap R inferInstance ≤ m := hR.measurable.comap_le
  have e1 : I.law[Z | m] =ᵐ[I.law] R :=
    (condExp_congr_ae hZ).trans (condExp_condExp_of_le hm I.sigma₁₂_le)
  have e2 := condExp_condExp_of_le (μ := I.law) (f := Z) hc hm'
  refine e2.symm.trans ((condExp_congr_ae e1).trans ?_)
  rw [condExp_of_stronglyMeasurable (hc.trans hm')
    ((measurable_iff_comap_le.2 le_rfl).stronglyMeasurable) integrable_condExp]

lemma measurable_condExp' (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    @Measurable _ _ Prod.instMeasurableSpace _ (condExp m I.law I.theta) :=
  (stronglyMeasurable_condExp.mono hm).measurable

end Instance

noncomputable def cl (t : ℝ) : ℝ := max 0 (min 1 t)
lemma cl_mem (t : ℝ) : cl t ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cl_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : cl t = t := by
  simp [cl, min_eq_right ht.2, max_eq_right ht.1]
lemma measurable_cl : Measurable cl := by unfold cl; fun_prop

theorem RegBO_le_of_two_point_main (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (c : ℝ)
    (h₂ : ∀ y ∈ Icc (0:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f y a - a) ^ 2 + (1 - α) * (f y b - b) ^ 2 ≤ c)
    (h₁ : ∀ y ∈ Icc (0:ℝ) 1, ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f a y - a) ^ 2 + (1 - α) * (f b y - b) ^ 2 ≤ c) :
    RegBO.{u} f ≤ (c : EReal) := by
  refine iSup₂_le fun I hBO => EReal.coe_le_coe_iff.2 ?_
  have hr1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₁ I.sigma₁_le
  have hr2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem I.sigma₂ I.sigma₂_le
  have hm1 : Measurable I.report₁ := I.measurable_condExp' I.sigma₁ I.sigma₁_le
  have hm2 : Measurable I.report₂ := I.measurable_condExp' I.sigma₂ I.sigma₂_le
  rw [lemma_2_1' f hf hfm I]
  rcases hBO with h | h
  · -- expert 2 is sufficient: Bayes = report₂
    have hB : I.report₂ =ᵐ[I.law] I.bayes := by
      filter_upwards [I.condExp_theta I.sigma₁₂ I.sigma₁₂_le, I.condExp_theta I.sigma₂ I.sigma₂_le, h]
        with p h1 h2 h3
      rw [Instance.report₂, Instance.bayes, h1, h2, h3]
    set G : ℝ → ℝ → ℝ := fun x y => (f (cl x) (cl y) - cl y) ^ 2 with hG
    have hGm : Measurable (Function.uncurry G) := by
      have := hfm.comp ((measurable_cl.comp measurable_fst).prodMk (measurable_cl.comp measurable_snd))
      exact (this.sub (measurable_cl.comp measurable_snd)).pow_const 2
    have hGb : ∀ x y, |G x y| ≤ 1 := by
      intro x y
      have := hf _ (cl_mem x) _ (cl_mem y)
      have h3 := cl_mem y
      simp only [hG]; rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [this.1, this.2, h3.1, h3.2]
    rw [integral_congr_ae (g := fun p => G (I.report₁ p) (I.report₂ p)) (by
      filter_upwards [hB, hr1, hr2] with p h1 h2 h3
      simp only [hG]; rw [cl_of_mem h2, cl_of_mem h3, h1])]
    exact integral_le_of_martingale I.law I.report₁ I.report₂ hm1 hm2 hr1 hr2
      (I.report_mart I.sigma₁ I.sigma₁_le_sigma₁₂ _ hB) G hGm 1 hGb c
      (fun y hy α hα a ha b hb e => by
        simp only [hG]; rw [cl_of_mem hy, cl_of_mem ha, cl_of_mem hb]
        exact h₂ y hy α hα a ha b hb e)
  · -- expert 1 is sufficient: Bayes = report₁
    have hB : I.report₁ =ᵐ[I.law] I.bayes := by
      filter_upwards [I.condExp_theta I.sigma₁₂ I.sigma₁₂_le, I.condExp_theta I.sigma₁ I.sigma₁_le, h]
        with p h1 h2 h3
      rw [Instance.report₁, Instance.bayes, h1, h2, h3]
    set G : ℝ → ℝ → ℝ := fun x y => (f (cl y) (cl x) - cl y) ^ 2 with hG
    have hGm : Measurable (Function.uncurry G) := by
      have := hfm.comp ((measurable_cl.comp measurable_snd).prodMk (measurable_cl.comp measurable_fst))
      exact (this.sub (measurable_cl.comp measurable_snd)).pow_const 2
    have hGb : ∀ x y, |G x y| ≤ 1 := by
      intro x y
      have := hf _ (cl_mem y) _ (cl_mem x)
      have h3 := cl_mem y
      simp only [hG]; rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [this.1, this.2, h3.1, h3.2]
    rw [integral_congr_ae (g := fun p => G (I.report₂ p) (I.report₁ p)) (by
      filter_upwards [hB, hr1, hr2] with p h1 h2 h3
      simp only [hG]; rw [cl_of_mem h2, cl_of_mem h3, h1])]
    exact integral_le_of_martingale I.law I.report₂ I.report₁ hm2 hm1 hr2 hr1
      (I.report_mart I.sigma₂ I.sigma₂_le_sigma₁₂ _ hB) G hGm 1 hGb c
      (fun y hy α hα a ha b hb e => by
        simp only [hG]; rw [cl_of_mem hy, cl_of_mem ha, cl_of_mem hb]
        exact h₁ y hy α hα a ha b hb e)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (c : ℝ)
    (h₂ : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f y a - a) ^ 2 + (1 - α) * (f y b - b) ^ 2 ≤ c)
    (h₁ : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f a y - a) ^ 2 + (1 - α) * (f b y - b) ^ 2 ≤ c) :
    RegBO.{u} f ≤ (c : EReal) :=
  RegBO_le_of_two_point_main f hf hfm c h₂ h₁
