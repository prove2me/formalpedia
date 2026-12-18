-- Prove2me | solution 2 for ReputationExit.proposition_5
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:06:50.482855+00:00
-- url     : https://prove2.me/submissions/79c61343-829c-44c7-a83b-c758bd373ce9

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

-- ===== part P5A =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5

-- ===== part P5B =====


namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma pw_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postWeight ς x) := by
  obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi, -⟩ := hA3
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := Bq) ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1

lemma pw_pos (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < ∫ t, G.postWeight ς x t := by
  have hint := pw_int G hς hA3 x
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := hA3
  rw [integral_pos_iff_support_of_nonneg (f := G.postWeight ς x)
    (fun t => (mul_pos (hppos t) (hqpos _)).le) hint]
  have : Function.support (G.postWeight ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hppos t) (hqpos _)).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

lemma pd_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postDensity ς x) := by
  unfold RegimeGame.postDensity
  exact (pw_int G hς hA3 x).div_const _

lemma pd_one (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]
  exact div_self (pw_pos G hς hA3 x).ne'

/-- The gain from attacking is affine in the cost. -/
lemma gain_eq (hς : 0 < ς) (hA3 : G.Assumption3 ς) (c : ℝ) (π : ℝ → ℝ) (x : ℝ)
    (hS : MeasurableSet {θ' | θ' < G.attackMass ς π θ'}) :
    G.gain ς c π x = (1 + c) * (∫ θ, {θ' | θ' < G.attackMass ς π θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ) - c := by
  unfold RegimeGame.gain
  have hpd := pd_int G hς hA3 x
  set S := {θ' | θ' < G.attackMass ς π θ'}
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have e : (fun θ => ((1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ) - c) * G.postDensity ς x θ) =
      fun θ => (1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) -
        c * G.postDensity ς x θ := by
    funext θ; ring
  rw [e, integral_sub (hind.const_mul _) (hpd.const_mul _), integral_const_mul,
    integral_const_mul, pd_one G hς hA3 x, mul_one]

/-- **Raising the cost of a failed attack strictly lowers the gain from attacking** against any
cutoff profile (proof of Proposition 5, p. 35: `U(c',x,y) - U(c,x,y) = (c'-c)[F_θ(θ*(y)|x) - 1] < 0`). -/
theorem gain_cost_strict (hς : 0 < ς) (hA3 : G.Assumption3 ς) (y x : ℝ) {c c' : ℝ}
    (hcc : c < c') :
    G.gain ς c' (RegimeGame.cutoff y).1 x < G.gain ς c (RegimeGame.cutoff y).1 x := by
  have hA3' := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpdpos, -⟩ := hA3'
  have hSe : {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} =
      {θ' | θ' < Qc G.q ((y - θ') / ς)} := by
    ext θ; simp only [mem_ofPred_eq, attack_cutoff G hς]
  have hS : MeasurableSet {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} := by
    rw [hSe]
    exact (isOpen_lt continuous_id ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς))).measurableSet
  rw [gain_eq G hς hA3 c' _ x hS, gain_eq G hς hA3 c _ x hS]
  set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} with hSdef
  set J := ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ with hJ
  have hpd := pd_int G hς hA3 x
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have hI : J < 1 := by
    have hpos : 0 < ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun θ => (hpdpos x θ).le)) hpd.integrableOn]
      have hsupp : Function.support (G.postDensity ς x) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpdpos x t).ne'
      rw [hsupp, univ_inter]
      simp
    have hmono : ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ ≤
        ∫ θ, (G.postDensity ς x θ - S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_mono (hpd.indicator measurableSet_Ici) (hpd.sub hind) (fun θ => ?_)
      by_cases h1 : θ ∈ Ici (1 : ℝ)
      · have hnot : θ ∉ S := by
          rw [hSe]; simp only [mem_ofPred_eq, not_lt]
          exact (Qc_le_one hqi hqpos hq1 _).trans h1
        simp [Set.indicator, h1, hnot]
      · have := hpdpos x θ
        by_cases h2 : θ ∈ S
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]; linarith
    rw [integral_sub hpd hind, pd_one G hς hA3 x] at hmono
    linarith
  nlinarith

end

end ReputationExit.P5

-- ===== part T2G =====


namespace ReputationExit.T2G

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_meas (π : AttackProfile) (hq : Measurable G.q) :
    Measurable (G.attackMass ς π.1) := by
  unfold RegimeGame.attackMass
  have hm : Measurable (fun z : ℝ × ℝ => π.1 (z.1 + ς * z.2) * G.q z.2) :=
    (π.2.1.comp (measurable_fst.add (measurable_snd.const_mul ς))).mul (hq.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) hm.stronglyMeasurable).measurable

lemma fail_meas (π : AttackProfile) (hq : Measurable G.q) :
    MeasurableSet {θ' | θ' < G.attackMass ς π.1 θ'} :=
  measurableSet_lt measurable_id (attackMass_meas G π hq)

end

end ReputationExit.T2G

namespace ReputationExit

open MeasureTheory Set Filter

theorem gainMixed_mean_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (hC : ∃ K, ∀ c ∈ C, |c| ≤ K) (γ : PMF C) :
    (∀ (π : AttackProfile) (x : ℝ),
      G.gainMixed ς γ π.1 x = G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x) ∧
    G.nash ς γ = {π | ∀ x,
      (0 < G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x → π.1 x = 1) ∧
      (G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x < 0 → π.1 x = 0)} := by
  obtain ⟨K, hK⟩ := hC
  have hqm : Measurable G.q := hA3.1.measurable
  have hγs : Summable (fun c : C => (γ c).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe γ ▸ ENNReal.one_ne_top)
  have hγ1 : ∑' c : C, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  have hγc : Summable (fun c : C => (γ c).toReal * c) := by
    refine Summable.of_norm_bounded (g := fun c : C => (γ c).toReal * K) (hγs.mul_right K)
      (fun c => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hK c c.2) ENNReal.toReal_nonneg
  have key : ∀ (π : AttackProfile) (x : ℝ),
      G.gainMixed ς γ π.1 x = G.gain ς (∑' c : C, (γ c).toReal * c) π.1 x := by
    intro π x
    have hS := T2G.fail_meas G (ς := ς) π hqm
    set I := ∫ θ, {θ' | θ' < G.attackMass ς π.1 θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ with hI
    unfold RegimeGame.gainMixed
    simp_rw [P5.gain_eq G hς hA3 _ π.1 x hS]
    rw [← hI]
    have e : (fun c : C => (γ c).toReal * ((1 + (c : ℝ)) * I - c)) =
        fun c => (γ c).toReal * I + ((γ c).toReal * c) * (I - 1) := by
      funext c; ring
    rw [e, (hγs.mul_right I).tsum_add (hγc.mul_right _), tsum_mul_right, tsum_mul_right, hγ1]
    ring
  refine ⟨key, ?_⟩
  ext π
  simp only [RegimeGame.nash, mem_ofPred_eq, key]

end ReputationExit

-- ===== part T2H =====


namespace ReputationExit.T2H

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_mem (hA3 : G.Assumption3 ς) (π : AttackProfile) (θ : ℝ) :
    G.attackMass ς π.1 θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hqc, -, hqpos, -, -, -, hqi, hq1, -⟩ := hA3
  unfold RegimeGame.attackMass
  have hm : AEStronglyMeasurable (fun e => π.1 (θ + ς * e)) volume :=
    (π.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable
  have hint : Integrable (fun e => π.1 (θ + ς * e) * G.q e) :=
    hqi.bdd_mul (c := 1) hm (Eventually.of_forall (fun e => by
      have := π.2.2 (θ + ς * e)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
  constructor
  · exact integral_nonneg (fun e => mul_nonneg (π.2.2 _).1 (hqpos e).le)
  · calc (∫ e, π.1 (θ + ς * e) * G.q e) ≤ ∫ e, G.q e :=
          integral_mono hint hqi (fun e => by
            have := π.2.2 (θ + ς * e)
            exact mul_le_of_le_one_left (hqpos e).le this.2)
      _ = 1 := hq1

end

end ReputationExit.T2H

namespace ReputationExit

open MeasureTheory Set Filter

theorem dominance_regions_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (π : AttackProfile) :
    (∀ θ < 0, θ < G.attackMass ς π.1 θ) ∧ (∀ θ, 1 ≤ θ → G.attackMass ς π.1 θ ≤ θ) ∧
    ∀ c : ℝ, -1 ≤ c → ∀ x : ℝ,
      (1 + c) * G.condCdfTheta ς x 0 - c ≤ G.gain ς c π.1 x ∧
      G.gain ς c π.1 x ≤ (1 + c) * G.condCdfTheta ς x 1 - c := by
  have hmem := T2H.attackMass_mem G hA3 π
  have hlow : ∀ θ < 0, θ < G.attackMass ς π.1 θ := fun θ hθ =>
    lt_of_lt_of_le hθ (hmem θ).1
  have hup : ∀ θ, 1 ≤ θ → G.attackMass ς π.1 θ ≤ θ := fun θ hθ => (hmem θ).2.trans hθ
  refine ⟨hlow, hup, fun c hc x => ?_⟩
  have hqm : Measurable G.q := hA3.1.measurable
  have hS := T2G.fail_meas G (ς := ς) π hqm
  have hpd := P5.pd_int G hς hA3 x
  have hpos : ∀ θ, 0 ≤ G.postDensity ς x θ := fun θ => (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le
  rw [P5.gain_eq G hς hA3 c π.1 x hS]
  set S := {θ' | θ' < G.attackMass ς π.1 θ'}
  have hI : (∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
      ∫ θ in S, G.postDensity ς x θ := by
    rw [← integral_indicator hS]; congr 1; funext θ
    by_cases h : θ ∈ S <;> simp [Set.indicator, h]
  rw [hI]
  have h1 : G.condCdfTheta ς x 0 ≤ ∫ θ in S, G.postDensity ς x θ := by
    unfold RegimeGame.condCdfTheta
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => hlow θ hθ))
  have h2 : ∫ θ in S, G.postDensity ς x θ ≤ G.condCdfTheta ς x 1 := by
    unfold RegimeGame.condCdfTheta
    refine setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => ?_))
    by_contra h
    have : 1 ≤ θ := (not_le.1 h).le
    exact absurd (hup θ this) (not_le.2 hθ)
  have hc' : 0 ≤ 1 + c := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hc']
  · nlinarith [mul_le_mul_of_nonneg_left h2 hc']

end ReputationExit

-- ===== part CX1 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The logistic density `q(e) = 1/(4 cosh²(e/2))`. -/
def qL (e : ℝ) : ℝ := 1 / (4 * cosh (e / 2) ^ 2)

lemma den_pos (e : ℝ) : 0 < 4 * cosh (e / 2) ^ 2 := by have := cosh_pos (e / 2); positivity

lemma qL_pos (e : ℝ) : 0 < qL e := by unfold qL; have := den_pos e; positivity

lemma qL_le (e : ℝ) : qL e ≤ 1 / 4 := by
  unfold qL
  have h1 := one_le_cosh (e / 2)
  rw [div_le_div_iff₀ (den_pos e) (by norm_num)]
  nlinarith

lemma qL_symm (e : ℝ) : qL (-e) = qL e := by
  unfold qL; rw [show -e / 2 = -(e / 2) by ring, cosh_neg]

lemma qL_cont : Continuous qL := by
  unfold qL
  exact continuous_const.div (continuous_const.mul ((continuous_cosh.comp
    (continuous_id.div_const 2)).pow 2)) (fun e => (den_pos e).ne')

/-- derivative of `qL` -/
def qL' (e : ℝ) : ℝ := -(4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) /
  (4 * cosh (e / 2) ^ 2) ^ 2

lemma qL_hasDeriv (e : ℝ) : HasDerivAt qL (qL' e) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) e := by
    simpa using (hasDerivAt_id e).div_const 2
  have h2 : HasDerivAt (fun e : ℝ => cosh (e / 2)) (sinh (e / 2) * (1 / 2)) e := h1.cosh
  have h3 : HasDerivAt (fun e : ℝ => 4 * cosh (e / 2) ^ 2)
      (4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) e := by
    have := (h2.pow 2).const_mul 4
    simpa [pow_one, Nat.cast_ofNat] using this
  have := h3.inv (den_pos e).ne'
  have hq : qL = fun e => (4 * cosh (e / 2) ^ 2)⁻¹ := funext fun e => one_div _
  rw [hq]; exact this

lemma qL'_abs_le (e : ℝ) : |qL' e| ≤ 1 := by
  unfold qL'
  have hc := cosh_pos (e / 2)
  have hc1 := one_le_cosh (e / 2)
  have hs : |sinh (e / 2)| ≤ cosh (e / 2) := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (x := -(e / 2)); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  have hd := den_pos e
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (4 * cosh (e / 2) ^ 2) ^ 2),
    div_le_one (by positivity)]
  rw [abs_neg]
  have e1 : |4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))| =
      4 * cosh (e / 2) * |sinh (e / 2)| := by
    rw [show 4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2))) =
      (4 * cosh (e / 2)) * sinh (e / 2) by ring, abs_mul, abs_of_pos (by positivity)]
  rw [e1]
  have : 4 * cosh (e / 2) * |sinh (e / 2)| ≤ 4 * cosh (e / 2) * cosh (e / 2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hD : 4 ≤ 4 * cosh (e / 2) ^ 2 := by nlinarith
  calc 4 * cosh (e / 2) * |sinh (e / 2)| ≤ 4 * cosh (e / 2) ^ 2 := by nlinarith
    _ ≤ (4 * cosh (e / 2) ^ 2) ^ 2 := by nlinarith

lemma qL_diff : Differentiable ℝ qL := fun e => (qL_hasDeriv e).differentiableAt

/-- `qL e ≤ 1/(1+e²)`. -/
lemma qL_le_inv (e : ℝ) : qL e ≤ (1 + e ^ 2)⁻¹ := by
  unfold qL
  rw [one_div]
  apply inv_anti₀ (by positivity)
  have h := cosh_sq (e / 2)
  have hs : |e / 2| ≤ |sinh (e / 2)| := by
    rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg _)
  have : (e / 2) ^ 2 ≤ sinh (e / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (sinh _)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

lemma qL_integrable : Integrable qL :=
  integrable_inv_one_add_sq.mono' qL_cont.aestronglyMeasurable
    (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_pos (qL_pos e)]; exact qL_le_inv e)

/-- antiderivative `F(e) = tanh(e/2)/2`. -/
def FL (e : ℝ) : ℝ := sinh (e / 2) / (2 * cosh (e / 2))

lemma FL_hasDeriv (e : ℝ) : HasDerivAt FL (qL e) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) e := by
    simpa using (hasDerivAt_id e).div_const 2
  have hs : HasDerivAt (fun e : ℝ => sinh (e / 2)) (cosh (e / 2) * (1 / 2)) e := h1.sinh
  have hc : HasDerivAt (fun e : ℝ => 2 * cosh (e / 2)) (2 * (sinh (e / 2) * (1 / 2))) e :=
    h1.cosh.const_mul 2
  have hc0 : 2 * cosh (e / 2) ≠ 0 := by have := cosh_pos (e / 2); positivity
  have := hs.div hc hc0
  have key : HasDerivAt FL ((cosh (e / 2) * (1 / 2) * (2 * cosh (e / 2)) - sinh (e / 2) *
      (2 * (sinh (e / 2) * (1 / 2)))) / (2 * cosh (e / 2)) ^ 2) e := this
  convert key using 1
  rw [show cosh (e / 2) * (1 / 2) * (2 * cosh (e / 2)) - sinh (e / 2) *
      (2 * (sinh (e / 2) * (1 / 2))) = 1 by nlinarith [cosh_sq (e / 2)]]
  unfold qL; ring

lemma FL_eq (e : ℝ) : FL e = (1 - exp (-e)) / (2 * (1 + exp (-e))) := by
  unfold FL
  rw [sinh_eq, cosh_eq]
  have h1 : exp (e / 2) ≠ 0 := (exp_pos _).ne'
  have h2 : exp (-e) = exp (-(e / 2)) * exp (-(e / 2)) := by rw [← exp_add]; ring_nf
  have h3 : exp (e / 2) * exp (-(e / 2)) = 1 := by rw [← exp_add]; simp
  rw [h2]
  have hp : 0 < exp (-(e / 2)) := exp_pos _
  have hq : 0 < exp (e / 2) := exp_pos _
  field_simp
  nlinarith [h3]

lemma FL_top : Tendsto FL atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun e : ℝ => exp (-e)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div
    ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add h))
    (by norm_num)
  simp only [sub_zero, add_zero, mul_one] at this
  refine this.congr (fun e => (FL_eq e).symm)

lemma FL_odd (e : ℝ) : FL (-e) = - FL e := by
  unfold FL; rw [show -e / 2 = -(e / 2) by ring, sinh_neg, cosh_neg]; ring

lemma FL_bot : Tendsto FL atBot (𝓝 (-(1 / 2))) := by
  have : Tendsto (fun e => - FL (-e)) atBot (𝓝 (-(1 / 2))) :=
    (FL_top.comp tendsto_neg_atBot_atTop).neg
  refine this.congr (fun e => ?_)
  rw [FL_odd, neg_neg]

lemma qL_integral : ∫ e, qL e = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto FL_hasDeriv qL_integrable FL_bot FL_top]; ring

/-- `cosh (u + v) ≤ cosh u * exp |v|` -/
lemma cosh_add_le (u v : ℝ) : cosh (u + v) ≤ cosh u * exp |v| := by
  rw [cosh_add]
  have hs : |sinh u| ≤ cosh u := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (x := -u); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  have h1 : cosh v + |sinh v| = exp |v| := by
    rw [abs_sinh, ← cosh_abs]; exact cosh_add_sinh _
  have h2 : sinh u * sinh v ≤ cosh u * |sinh v| := by
    calc sinh u * sinh v ≤ |sinh u * sinh v| := le_abs_self _
      _ = |sinh u| * |sinh v| := abs_mul _ _
      _ ≤ cosh u * |sinh v| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hc := cosh_pos u
  nlinarith [h1]

/-- likelihood-ratio bound: `qL b * exp (-|a - b|) ≤ qL a`. -/
lemma qL_ratio (a b : ℝ) : qL b * exp (-|a - b|) ≤ qL a := by
  have h := cosh_add_le (b / 2) ((a - b) / 2)
  rw [show b / 2 + (a - b) / 2 = a / 2 by ring] at h
  have ha := cosh_pos (a / 2)
  have hb := cosh_pos (b / 2)
  have he : exp |(a - b) / 2| ^ 2 = exp |a - b| := by
    rw [← exp_nat_mul, abs_div, abs_two]; push_cast; ring_nf
  have hsq : cosh (a / 2) ^ 2 ≤ cosh (b / 2) ^ 2 * exp |a - b| := by
    rw [← he, ← mul_pow]; exact pow_le_pow_left₀ ha.le h 2
  have hE := exp_pos |a - b|
  unfold qL
  calc 1 / (4 * cosh (b / 2) ^ 2) * exp (-|a - b|) =
        1 / (4 * (cosh (b / 2) ^ 2 * exp |a - b|)) := by rw [exp_neg]; field_simp
    _ ≤ 1 / (4 * cosh (a / 2) ^ 2) := one_div_le_one_div_of_le (den_pos a) (by linarith)

/-- monotone likelihood ratio (log-concavity): for `u1 ≤ u2`, `d ≥ 0`,
`qL (u2 + d) * qL u1 ≤ qL (u1 + d) * qL u2`. -/
lemma qL_mlr {u1 u2 d : ℝ} (hu : u1 ≤ u2) (hd : 0 ≤ d) :
    qL (u2 + d) * qL u1 ≤ qL (u1 + d) * qL u2 := by
  have key : cosh ((u1 + d) / 2) * cosh (u2 / 2) ≤ cosh ((u2 + d) / 2) * cosh (u1 / 2) := by
    have e1 : cosh ((u1 + d) / 2) * cosh (u2 / 2) =
        (cosh ((u1 + d + u2) / 2) + cosh ((u1 + d - u2) / 2)) / 2 := by
      rw [show (u1 + d + u2) / 2 = (u1 + d) / 2 + u2 / 2 by ring,
        show (u1 + d - u2) / 2 = (u1 + d) / 2 + -(u2 / 2) by ring, cosh_add, cosh_add,
        cosh_neg, sinh_neg]; ring
    have e2 : cosh ((u2 + d) / 2) * cosh (u1 / 2) =
        (cosh ((u1 + d + u2) / 2) + cosh ((u2 + d - u1) / 2)) / 2 := by
      rw [show (u1 + d + u2) / 2 = (u2 + d) / 2 + u1 / 2 by ring,
        show (u2 + d - u1) / 2 = (u2 + d) / 2 + -(u1 / 2) by ring, cosh_add, cosh_add,
        cosh_neg, sinh_neg]; ring
    rw [e1, e2]
    have : cosh ((u1 + d - u2) / 2) ≤ cosh ((u2 + d - u1) / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg (by linarith : (0:ℝ) ≤ (u2 + d - u1) / 2), abs_le]
      constructor <;> linarith
    linarith
  have h1 := cosh_pos ((u1 + d) / 2)
  have h2 := cosh_pos (u2 / 2)
  have h3 := cosh_pos ((u2 + d) / 2)
  have h4 := cosh_pos (u1 / 2)
  have ksq : (cosh ((u1 + d) / 2) * cosh (u2 / 2)) ^ 2 ≤
      (cosh ((u2 + d) / 2) * cosh (u1 / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) key 2
  unfold qL
  rw [div_mul_div_comm, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [ksq]

end

end ReputationExit.CX

-- ===== part CX2 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology

/-- **Monotone likelihood ratio implies first-order dominance.** If `w1/w0` is nondecreasing
(cross-multiplied form) and both densities have the same total mass, then a bounded nonincreasing
function has a smaller `w1`-integral than `w0`-integral. -/
theorem mlr_fosd (w0 w1 g : ℝ → ℝ) (hw0 : ∀ θ, 0 < w0 θ)
    (hi0 : Integrable w0) (hi1 : Integrable w1) (heq : ∫ θ, w1 θ = ∫ θ, w0 θ)
    (hmlr : ∀ θ θ', θ ≤ θ' → w1 θ * w0 θ' ≤ w1 θ' * w0 θ)
    (hg : Antitone g) (hgm : Measurable g) {M : ℝ} (hM : ∀ θ, |g θ| ≤ M) :
    ∫ θ, w1 θ * g θ ≤ ∫ θ, w0 θ * g θ := by
  set S := {θ | w0 θ ≤ w1 θ} with hSdef
  have hup : ∀ θ θ', θ ∈ S → θ ≤ θ' → θ' ∈ S := by
    intro θ θ' hθ hle
    have h := hmlr θ θ' hle
    have hθ' : w0 θ ≤ w1 θ := hθ
    show w0 θ' ≤ w1 θ'
    have h1 : w0 θ * w0 θ' ≤ w1 θ * w0 θ' := mul_le_mul_of_nonneg_right hθ' (hw0 θ').le
    have h2 : w0 θ' * w0 θ ≤ w1 θ' * w0 θ := by linarith
    exact le_of_mul_le_mul_right h2 (hw0 θ)
  -- a constant `g0` with `(w1 - w0) * g ≤ (w1 - w0) * g0` pointwise
  have hkey : ∃ g0 : ℝ, ∀ θ, (w1 θ - w0 θ) * g θ ≤ (w1 θ - w0 θ) * g0 := by
    by_cases hne : S.Nonempty
    · by_cases hb : BddBelow S
      · refine ⟨g (sInf S), fun θ => ?_⟩
        rcases lt_trichotomy θ (sInf S) with h | h | h
        · have hn : θ ∉ S := fun hm => absurd (csInf_le hb hm) (not_le.2 h)
          have hlt : w1 θ < w0 θ := lt_of_not_ge hn
          have := hg h.le
          nlinarith
        · rw [h]
        · obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne h
          have hm : θ ∈ S := hup s θ hs hslt.le
          have hge : w0 θ ≤ w1 θ := hm
          have := hg h.le
          nlinarith
      · refine ⟨M, fun θ => ?_⟩
        have hm : θ ∈ S := by
          rw [not_bddBelow_iff] at hb
          obtain ⟨s, hs, hslt⟩ := hb θ
          exact hup s θ hs hslt.le
        have hge : w0 θ ≤ w1 θ := hm
        have := (abs_le.1 (hM θ)).2
        nlinarith
    · refine ⟨-M, fun θ => ?_⟩
      have hn : θ ∉ S := fun hm => hne ⟨θ, hm⟩
      have hlt : w1 θ < w0 θ := lt_of_not_ge hn
      have := (abs_le.1 (hM θ)).1
      nlinarith
  obtain ⟨g0, hg0⟩ := hkey
  have hbd : ∀ᵐ θ ∂volume, ‖g θ‖ ≤ M := Eventually.of_forall (fun θ => by
    rw [Real.norm_eq_abs]; exact hM θ)
  have i1 : Integrable (fun θ => w1 θ * g θ) := hi1.mul_bdd hgm.aestronglyMeasurable hbd
  have i0 : Integrable (fun θ => w0 θ * g θ) := hi0.mul_bdd hgm.aestronglyMeasurable hbd
  have hd : Integrable (fun θ => (w1 θ - w0 θ) * g θ) := by
    have := i1.sub i0
    refine this.congr (Eventually.of_forall fun θ => ?_); simp only [Pi.sub_apply]; ring
  have hd0 : Integrable (fun θ => (w1 θ - w0 θ) * g0) := (hi1.sub hi0).mul_const g0
  have h1 : ∫ θ, (w1 θ - w0 θ) * g θ ≤ ∫ θ, (w1 θ - w0 θ) * g0 :=
    integral_mono hd hd0 hg0
  have h2 : ∫ θ, (w1 θ - w0 θ) * g0 = 0 := by
    rw [integral_mul_const, integral_sub hi1 hi0, heq, sub_self, zero_mul]
  have h3 : ∫ θ, (w1 θ - w0 θ) * g θ = (∫ θ, w1 θ * g θ) - ∫ θ, w0 θ * g θ := by
    calc ∫ θ, (w1 θ - w0 θ) * g θ = ∫ θ, (w1 θ * g θ - w0 θ * g θ) := by
          congr 1; ext θ; ring
      _ = _ := integral_sub i1 i0
  linarith

end ReputationExit.CX

-- ===== part CX3 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real ProbabilityTheory

noncomputable section

/-- The standard Gaussian prior centred at `1/2`. -/
def pG (θ : ℝ) : ℝ := gaussianPDFReal (1 / 2) 1 θ

lemma pG_pos (θ : ℝ) : 0 < pG θ := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pG_int : Integrable pG := integrable_gaussianPDFReal _ _

lemma pG_one : ∫ θ, pG θ = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero

lemma pG_eq (θ : ℝ) : pG θ = (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
    exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := rfl

lemma pG_cont : Continuous pG := by
  have : pG = fun θ => (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
      exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := funext pG_eq
  rw [this]; fun_prop

lemma pG_diff : Differentiable ℝ pG := by
  have : pG = fun θ => (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
      exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := funext pG_eq
  rw [this]; fun_prop

lemma pG_le (θ : ℝ) : pG θ ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by
  rw [pG_eq]
  have h0 : 0 ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  have h1 : exp (-(θ - 1 / 2) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [exp_le_one_iff]; push_cast
    have := sq_nonneg (θ - 1 / 2); linarith
  calc _ ≤ (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

lemma pG_symm (x : ℝ) : pG (1 / 2 + x) = pG (1 / 2 - x) := by
  rw [pG_eq, pG_eq]; congr 2; ring

lemma pG_exp (b : ℝ) : Integrable (fun θ => pG θ * exp (b * θ)) := by
  have h := integrable_exp_mul_gaussianReal (μ := 1 / 2) (v := 1) b
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Eventually.of_forall fun θ => ?_)
  simp only [gaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]; rfl

end

end ReputationExit.CX

-- ===== part CX4 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The counterexample game: Gaussian prior `N(1/2,1)`, logistic noise. -/
def G0 : RegimeGame := ⟨1, one_pos, fun c => 2 * c, 1 / 2, pG, qL⟩

variable {ς : ℝ}

lemma qs_cont (ς x : ℝ) : Continuous (fun θ : ℝ => qL ((x - θ) / ς)) :=
  qL_cont.comp ((continuous_const.sub continuous_id).div_const ς)

lemma pw_eq (x θ : ℝ) : G0.postWeight ς x θ = pG θ * qL ((x - θ) / ς) := rfl

lemma pw_pos (x θ : ℝ) : 0 < G0.postWeight ς x θ := by
  rw [pw_eq]; exact mul_pos (pG_pos θ) (qL_pos _)

lemma pw_int (x : ℝ) : Integrable (G0.postWeight ς x) := by
  have : Integrable (fun θ => pG θ * qL ((x - θ) / ς)) :=
    pG_int.mul_bdd (qs_cont ς x).aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (qL_pos _)]; exact qL_le _)
  exact this

lemma pw_cont (x : ℝ) : Continuous (G0.postWeight ς x) := by
  have : Continuous (fun θ => pG θ * qL ((x - θ) / ς)) := pG_cont.mul (qs_cont ς x)
  exact this

lemma Z_pos (x : ℝ) : 0 < ∫ t, G0.postWeight ς x t := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (pw_pos x θ).le) (pw_int x)]
  have : Function.support (G0.postWeight ς x) = univ := by
    ext θ; simp [(pw_pos (ς := ς) x θ).ne']
  rw [this]; simp

lemma post_pos (x θ : ℝ) : 0 < G0.postDensity ς x θ :=
  div_pos (pw_pos x θ) (Z_pos x)

lemma post_int (x : ℝ) : Integrable (G0.postDensity ς x) :=
  (pw_int x).div_const _

lemma post_one (x : ℝ) : ∫ θ, G0.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]; exact div_self (Z_pos x).ne'

lemma post_cont (x : ℝ) : Continuous (G0.postDensity ς x) :=
  (pw_cont x).div_const _

lemma post_diff (x : ℝ) : Differentiable ℝ (G0.postDensity ς x) := by
  have h : Differentiable ℝ (fun θ => pG θ * qL ((x - θ) / ς)) :=
    pG_diff.mul (qL_diff.comp ((differentiable_const _ |>.sub differentiable_id).div_const ς))
  exact h.div_const _

/-- the monotone likelihood ratio of posteriors -/
lemma post_mlr {x x' : ℝ} (hς : 0 < ς) (hx : x ≤ x') (θ θ' : ℝ) (hθ : θ ≤ θ') :
    G0.postDensity ς x' θ * G0.postDensity ς x θ' ≤
      G0.postDensity ς x' θ' * G0.postDensity ς x θ := by
  have hu : (x - θ') / ς ≤ (x - θ) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  have hd : 0 ≤ (x' - x) / ς := div_nonneg (by linarith) hς.le
  have h := qL_mlr hu hd
  rw [show (x - θ) / ς + (x' - x) / ς = (x' - θ) / ς by ring,
    show (x - θ') / ς + (x' - x) / ς = (x' - θ') / ς by ring] at h
  unfold RegimeGame.postDensity
  rw [pw_eq, pw_eq, pw_eq, pw_eq]
  set Z1 := ∫ t, G0.postWeight ς x' t
  set Z0 := ∫ t, G0.postWeight ς x t
  have hK : 0 ≤ pG θ * pG θ' / (Z1 * Z0) :=
    div_nonneg (mul_pos (pG_pos θ) (pG_pos θ')).le (mul_pos (Z_pos x') (Z_pos x)).le
  have e1 : pG θ * qL ((x' - θ) / ς) / Z1 * (pG θ' * qL ((x - θ') / ς) / Z0) =
      pG θ * pG θ' / (Z1 * Z0) * (qL ((x' - θ) / ς) * qL ((x - θ') / ς)) := by ring
  have e2 : pG θ' * qL ((x' - θ') / ς) / Z1 * (pG θ * qL ((x - θ) / ς) / Z0) =
      pG θ * pG θ' / (Z1 * Z0) * (qL ((x' - θ') / ς) * qL ((x - θ) / ς)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h hK

lemma setInt_eq (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Iic a, f t = ∫ t, f t * (Iic a).indicator (fun _ => (1 : ℝ)) t := by
  rw [← integral_indicator measurableSet_Iic]
  congr 1; ext t
  by_cases h : t ∈ Iic a <;> simp [h]

lemma ind_anti (a : ℝ) : Antitone ((Iic a).indicator (fun _ => (1 : ℝ))) := by
  intro s t hst
  by_cases ht : t ∈ Iic a
  · have hs : s ∈ Iic a := le_trans hst ht
    simp [hs, ht]
  · by_cases hs : s ∈ Iic a <;> simp [hs, ht]

lemma condCdfTheta_anti (hς : 0 < ς) (θ0 : ℝ) :
    Antitone (fun x => G0.condCdfTheta ς x θ0) := by
  intro x x' hx
  show ∫ t in Iic θ0, G0.postDensity ς x' t ≤ ∫ t in Iic θ0, G0.postDensity ς x t
  rw [setInt_eq, setInt_eq]
  refine mlr_fosd (G0.postDensity ς x) (G0.postDensity ς x') _ (post_pos x) (post_int x)
    (post_int x') (by rw [post_one, post_one]) (post_mlr hς hx) (ind_anti θ0)
    (measurable_const.indicator measurableSet_Iic) (M := 1) (fun t => ?_)
  by_cases h : t ∈ Iic θ0 <;> simp [h]

end

end ReputationExit.CX

-- ===== part CX5 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

variable {ς : ℝ}

lemma qsd_int (hς : 0 < ς) (θ : ℝ) : Integrable (fun t => qL ((t - θ) / ς) / ς) :=
  (((qL_integrable.comp_div hς.ne').comp_sub_right θ)).div_const ς

lemma K_int (x t : ℝ) :
    Integrable (fun θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) :=
  (post_int x).bdd_mul ((qs_cont ς t).div_const ς).aestronglyMeasurable
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (by rw [abs_of_pos (qL_pos _)]; exact qL_le _)
        (abs_nonneg _) |>.trans (le_refl _))

lemma sd_pos (hς : 0 < ς) (x t : ℝ) : 0 < G0.secondDensity ς x t := by
  show 0 < ∫ θ, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ
  have hp : ∀ θ, 0 < qL ((t - θ) / ς) / ς * G0.postDensity ς x θ := fun θ =>
    mul_pos (div_pos (qL_pos _) hς) (post_pos x θ)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hp θ).le) (K_int x t)]
  have : Function.support (fun θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp θ).ne'
  rw [this]; simp

lemma sd_diff (hς : 0 < ς) (x : ℝ) : Differentiable ℝ (G0.secondDensity ς x) := by
  intro x0
  have hF' : ∀ x' θ, HasDerivAt (fun x' => qL ((x' - θ) / ς) / ς * G0.postDensity ς x θ)
      (qL' ((x' - θ) / ς) * (1 / ς) / ς * G0.postDensity ς x θ) x' := by
    intro x' θ
    have ha : HasDerivAt (fun x' : ℝ => (x' - θ) / ς) (1 / ς) x' := by
      simpa using ((hasDerivAt_id x').sub_const θ).div_const ς
    exact (((qL_hasDeriv _).comp x' ha).div_const ς).mul_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x0)
    (F := fun x' θ => qL ((x' - θ) / ς) / ς * G0.postDensity ς x θ)
    (F' := fun x' θ => qL' ((x' - θ) / ς) * (1 / ς) / ς * G0.postDensity ς x θ)
    (bound := fun θ => 1 / ς / ς * G0.postDensity ς x θ) univ_mem
    (Eventually.of_forall fun x' => (K_int x x').aestronglyMeasurable) (K_int x x0)
    ?_ ?_ ((post_int x).const_mul _) (Eventually.of_forall fun θ x' _ => hF' x' θ)
  · exact h.2.differentiableAt
  · have hc : Continuous (fun θ => qL' ((x0 - θ) / ς)) := by
      unfold qL'
      have : Continuous (fun θ : ℝ => (x0 - θ) / ς / 2) :=
        ((continuous_const.sub continuous_id).div_const ς).div_const 2
      refine Continuous.div (by fun_prop) (by fun_prop) (fun θ => ?_)
      have := den_pos ((x0 - θ) / ς); positivity
    exact ((hc.mul_const _).div_const _ |>.mul (post_cont x)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x' _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (post_pos x θ), abs_div, abs_mul,
      abs_of_pos (show (0:ℝ) < 1 / ς by positivity), abs_of_pos hς]
    have h1 := qL'_abs_le ((x' - θ) / ς)
    have hp := (post_pos (ς := ς) x θ).le
    have : |qL' ((x' - θ) / ς)| * (1 / ς) / ς ≤ 1 / ς / ς := by
      rw [div_le_div_iff_of_pos_right hς]
      exact mul_le_of_le_one_left (by positivity) h1
    exact mul_le_mul_of_nonneg_right this hp

lemma FL_mono : Monotone FL :=
  monotone_of_deriv_nonneg (fun e => (FL_hasDeriv e).differentiableAt)
    (fun e => by rw [(FL_hasDeriv e).deriv]; exact (qL_pos e).le)

lemma FL_cont : Continuous FL :=
  continuous_iff_continuousAt.2 fun e => (FL_hasDeriv e).continuousAt

lemma FL_abs (e : ℝ) : |FL e| ≤ 1 / 2 := by
  unfold FL
  have hc := cosh_pos (e / 2)
  have hs : |sinh (e / 2)| ≤ cosh (e / 2) := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (-(e / 2)); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * cosh (e / 2)), div_le_iff₀ (by positivity)]
  linarith

lemma inner_Iic (hς : 0 < ς) (a θ : ℝ) :
    ∫ t in Iic a, qL ((t - θ) / ς) / ς = FL ((a - θ) / ς) + 1 / 2 := by
  have ha : ∀ t, HasDerivAt (fun t : ℝ => (t - θ) / ς) (1 / ς) t := fun t => by
    simpa using ((hasDerivAt_id t).sub_const θ).div_const ς
  have hd : ∀ t, HasDerivAt (fun t => FL ((t - θ) / ς)) (qL ((t - θ) / ς) / ς) t := fun t => by
    have h2 := (FL_hasDeriv ((t - θ) / ς)).comp t (ha t)
    rw [mul_one_div] at h2; exact h2
  have hlim : Tendsto (fun t : ℝ => (t - θ) / ς) atBot atBot := by
    have : Tendsto (fun t : ℝ => t - θ) atBot atBot := by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right _ (-θ) tendsto_id
    exact this.atBot_div_const hς
  rw [integral_Iic_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
    (fun t _ => hd t) (qsd_int hς θ).integrableOn (FL_bot.comp hlim)]
  ring

lemma condCdfSignal_eq (hς : 0 < ς) (x a : ℝ) :
    G0.condCdfSignal ς x a = ∫ θ, G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := by
  show ∫ t in Iic a, (∫ θ, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ) = _
  have hK : Continuous (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => qL ((p.1 - p.2) / ς)) :=
      qL_cont.comp ((continuous_fst.sub continuous_snd).div_const ς)
    exact (h1.div_const ς).mul ((post_cont x).comp continuous_snd)
  have hnn : ∀ t θ, 0 ≤ qL ((t - θ) / ς) / ς * G0.postDensity ς x θ := fun t θ =>
    mul_nonneg (div_pos (qL_pos _) hς).le (post_pos x θ).le
  have hin : ∀ θ, ∫ t in Iic a, qL ((t - θ) / ς) / ς * G0.postDensity ς x θ =
      G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2) := fun θ => by
    rw [integral_mul_const, inner_Iic hς, mul_comm]
  have hg : Integrable (fun θ => G0.postDensity ς x θ * (FL ((a - θ) / ς) + 1 / 2)) :=
    (post_int x).mul_bdd (c := 1) ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun θ => by
        have := abs_le.1 (FL_abs ((a - θ) / ς))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  have hint : Integrable (Function.uncurry
      (fun t θ => qL ((t - θ) / ς) / ς * G0.postDensity ς x θ))
      ((volume.restrict (Iic a)).prod volume) := by
    rw [integrable_prod_iff' hK.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
    · have := ((qsd_int hς θ).mul_const (G0.postDensity ς x θ)).integrableOn (s := Iic a)
      exact this
    refine hg.congr (Eventually.of_forall fun θ => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hin θ]
    congr 1; ext t; rw [Real.norm_eq_abs, abs_of_nonneg (hnn t θ)]
  rw [integral_integral_swap hint]
  congr 1; ext θ; exact hin θ

lemma condCdfSignal_anti (hς : 0 < ς) (a : ℝ) :
    Antitone (fun x => G0.condCdfSignal ς x a) := by
  intro x x' hx
  show G0.condCdfSignal ς x' a ≤ G0.condCdfSignal ς x a
  rw [condCdfSignal_eq hς, condCdfSignal_eq hς]
  have hganti : Antitone (fun θ => FL ((a - θ) / ς) + 1 / 2) := by
    intro s t hst
    have : (a - t) / ς ≤ (a - s) / ς := div_le_div_of_nonneg_right (by linarith) hς.le
    have := FL_mono this
    linarith
  refine mlr_fosd (G0.postDensity ς x) (G0.postDensity ς x') _ (post_pos x) (post_int x)
    (post_int x') (by rw [post_one, post_one]) (post_mlr hς hx) hganti
    ((FL_cont.comp ((continuous_const.sub continuous_id).div_const ς)).add
      continuous_const).measurable (M := 1) (fun θ => ?_)
  have := abs_le.1 (FL_abs ((a - θ) / ς))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Assumption 3 holds for the Gaussian–logistic game at every noise level.** -/
theorem G0_A3 (hς : 0 < ς) : G0.Assumption3 ς := by
  refine ⟨qL_cont, pG_cont, qL_pos, pG_pos, ⟨1 / 4, ?_⟩, ⟨(√(2 * π * ((1 : NNReal) : ℝ)))⁻¹, ?_⟩, qL_integrable, qL_integral,
    pG_int, pG_one, qL_symm, fun x => pG_symm x, by norm_num [G0], post_pos, post_diff,
    condCdfTheta_anti hς, sd_pos hς, sd_diff hς, condCdfSignal_anti hς⟩
  · rintro _ ⟨e, rfl⟩; exact qL_le e
  · rintro _ ⟨e, rfl⟩; exact pG_le e

end

end ReputationExit.CX

-- ===== part CX6 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology Real

noncomputable section

variable {ς : ℝ}

lemma expAbs_int (hς : 0 < ς) : Integrable (fun θ => pG θ * exp (|θ - 1| / ς)) := by
  have h1 := (pG_exp (1 / ς)).mul_const (exp (-(1 / ς)))
  have h2 := (pG_exp (-(1 / ς))).mul_const (exp (1 / ς))
  refine (h1.add h2).mono' ((pG_cont.mul ((continuous_id.sub continuous_const).abs.div_const ς
    |>.rexp)).aestronglyMeasurable) (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pG_pos θ) (exp_pos _))]
  simp only [Pi.add_apply]
  have hp := (pG_pos θ).le
  have e1 : exp (1 / ς * θ) * exp (-(1 / ς)) = exp ((θ - 1) / ς) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(1 / ς) * θ) * exp (1 / ς) = exp (-(θ - 1) / ς) := by
    rw [← exp_add]; congr 1; ring
  have hb : exp (|θ - 1| / ς) ≤ exp ((θ - 1) / ς) + exp (-(θ - 1) / ς) := by
    rcases le_total 0 (θ - 1) with h | h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-(θ - 1) / ς)]
    · rw [abs_of_nonpos h, neg_div]; linarith [exp_pos ((θ - 1) / ς)]
  calc pG θ * exp (|θ - 1| / ς) ≤ pG θ * (exp ((θ - 1) / ς) + exp (-(θ - 1) / ς)) :=
        mul_le_mul_of_nonneg_left hb hp
    _ = pG θ * exp (1 / ς * θ) * exp (-(1 / ς)) + pG θ * exp (-(1 / ς) * θ) * exp (1 / ς) := by
        rw [mul_assoc, mul_assoc, e1, e2]; ring

/-- **Uniform posterior tail bound**: `P(θ ≤ 1 | x) ≤ 1 - δ` for every signal. -/
theorem post_tail (hς : 0 < ς) : ∃ δ > 0, ∀ x, G0.condCdfTheta ς x 1 ≤ 1 - δ := by
  set M0 := ∫ θ, pG θ * exp (|θ - 1| / ς)
  set N0 := ∫ θ in Ioc 1 2, pG θ
  have hN0 : 0 < N0 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun θ => (pG_pos θ).le)
      pG_int.integrableOn]
    have : Function.support pG = univ := by ext θ; simp [(pG_pos θ).ne']
    rw [this, univ_inter, Real.volume_Ioc]; norm_num
  have hM0 : 0 < M0 := by
    rw [integral_pos_iff_support_of_nonneg (fun θ => (mul_pos (pG_pos θ) (exp_pos _)).le)
      (expAbs_int hς)]
    have : Function.support (fun θ => pG θ * exp (|θ - 1| / ς)) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (pG_pos θ) (exp_pos (|θ - 1| / ς))).ne'
    rw [this]; simp
  refine ⟨exp (-(1 / ς)) * N0 / M0, by positivity, fun x => ?_⟩
  set b := (x - 1) / ς
  have hqb := qL_pos b
  -- denominator bound
  have hden : ∫ t, G0.postWeight ς x t ≤ qL b * M0 := by
    rw [← integral_const_mul]
    refine integral_mono (pw_int x) ((expAbs_int hς).const_mul _) (fun θ => ?_)
    show pG θ * qL ((x - θ) / ς) ≤ qL b * (pG θ * exp (|θ - 1| / ς))
    have h := qL_ratio b ((x - θ) / ς)
    have e : |b - (x - θ) / ς| = |θ - 1| / ς := by
      simp only [b]; rw [show (x - 1) / ς - (x - θ) / ς = (θ - 1) / ς by ring, abs_div,
        abs_of_pos hς]
    rw [e] at h
    have h' : qL ((x - θ) / ς) ≤ qL b * exp (|θ - 1| / ς) := by
      have hE := exp_pos (|θ - 1| / ς)
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE] at h
      exact h
    calc pG θ * qL ((x - θ) / ς) ≤ pG θ * (qL b * exp (|θ - 1| / ς)) :=
          mul_le_mul_of_nonneg_left h' (pG_pos θ).le
      _ = _ := by ring
  -- numerator bound
  have hnum : qL b * exp (-(1 / ς)) * N0 ≤ ∫ t in Ioi 1, G0.postWeight ς x t := by
    have h1 : ∫ t in Ioc 1 2, G0.postWeight ς x t ≤ ∫ t in Ioi 1, G0.postWeight ς x t :=
      setIntegral_mono_set (pw_int x).integrableOn
        (Eventually.of_forall fun θ => (pw_pos x θ).le) (Eventually.of_forall Ioc_subset_Ioi_self)
    have h2 : ∫ t in Ioc 1 2, qL b * exp (-(1 / ς)) * pG t ≤
        ∫ t in Ioc 1 2, G0.postWeight ς x t := by
      refine setIntegral_mono_on (pG_int.integrableOn.const_mul _) (pw_int x).integrableOn
        measurableSet_Ioc (fun θ hθ => ?_)
      show qL b * exp (-(1 / ς)) * pG θ ≤ pG θ * qL ((x - θ) / ς)
      have h := qL_ratio ((x - θ) / ς) b
      have e : |(x - θ) / ς - b| = |θ - 1| / ς := by
        simp only [b]; rw [show (x - θ) / ς - (x - 1) / ς = -((θ - 1) / ς) by ring, abs_neg,
          abs_div, abs_of_pos hς]
      rw [e] at h
      have hle : |θ - 1| / ς ≤ 1 / ς := by
        rw [abs_of_nonneg (by linarith [hθ.1])]
        exact div_le_div_of_nonneg_right (by linarith [hθ.2]) hς.le
      have hx : exp (-(1 / ς)) ≤ exp (-(|θ - 1| / ς)) := exp_le_exp.2 (by linarith)
      have : qL b * exp (-(1 / ς)) ≤ qL ((x - θ) / ς) :=
        (mul_le_mul_of_nonneg_left hx hqb.le).trans h
      nlinarith [(pG_pos θ).le]
    rw [integral_const_mul] at h2
    linarith
  -- posterior tail
  have hZ := Z_pos (ς := ς) x
  have hsplit : G0.condCdfTheta ς x 1 + ∫ t in Ioi 1, G0.postDensity ς x t = 1 := by
    have := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))) (post_int (ς := ς) x)
    rw [compl_Iic, post_one] at this; exact this
  have htail : exp (-(1 / ς)) * N0 / M0 ≤ ∫ t in Ioi 1, G0.postDensity ς x t := by
    show _ ≤ ∫ t in Ioi 1, G0.postWeight ς x t / ∫ t, G0.postWeight ς x t
    rw [integral_div, le_div_iff₀ hZ]
    calc exp (-(1 / ς)) * N0 / M0 * ∫ t, G0.postWeight ς x t ≤
          exp (-(1 / ς)) * N0 / M0 * (qL b * M0) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = qL b * exp (-(1 / ς)) * N0 := by field_simp
      _ ≤ _ := hnum
  linarith

/-- For a large cost of failure, attacking is strictly dominated at every signal. -/
theorem gain_neg (hς : 0 < ς) : ∃ c > 0, ∀ (pr : AttackProfile) (x : ℝ), G0.gain ς c pr.1 x < 0 := by
  obtain ⟨δ, hδ, hb⟩ := post_tail hς
  refine ⟨1 / δ, by positivity, fun pr x => ?_⟩
  have h := ((dominance_regions_main G0 hς (G0_A3 hς) pr).2.2 (1 / δ)
    (by have : 0 < 1 / δ := by positivity
        linarith) x).2
  have h1 := hb x
  have hc : (1 + 1 / δ) * G0.condCdfTheta ς x 1 ≤ (1 + 1 / δ) * (1 - δ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (1 + 1 / δ) * (1 - δ) - 1 / δ = -δ := by field_simp; ring
  linarith

end

end ReputationExit.CX

-- ===== part CX7 =====


namespace ReputationExit.CX

open MeasureTheory Set Filter Topology

/-- No cutoff profile survives the first round of deletion when attacking is strictly dominated. -/
lemma cutoff_not_survives {ς c : ℝ} (hneg : ∀ (pr : AttackProfile) (x : ℝ), G0.gain ς c pr.1 x < 0)
    (xs : ℝ) : ¬ G0.SurvivesIDSDS ς c (RegimeGame.cutoff xs) := by
  intro h
  have hk := h 1
  simp only [RegimeGame.undominated, mem_setOf_eq] at hk
  have h0 := (hk.2 (xs - 1)).1 (fun pr _ => hneg pr (xs - 1))
  have : (RegimeGame.cutoff xs).1 (xs - 1) = 1 := by
    simp [RegimeGame.cutoff, Set.indicator]
  rw [this] at h0; norm_num at h0

theorem proposition_5_false :
    ¬ (∀ G : RegimeGame, ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Ioi 0) ∧
        ∀ c > 0, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c) := by
  intro h
  obtain ⟨ςt, hςt, hall⟩ := h G0
  have hς : (0 : ℝ) < ςt / 2 := by positivity
  obtain ⟨xstar, -, h1, -⟩ := hall (ςt / 2) ⟨hς, by linarith⟩ (G0_A3 hς)
  obtain ⟨c, hc, hneg⟩ := gain_neg hς
  exact cutoff_not_survives hneg (xstar c) (h1 c hc).1

theorem proposition_5_cutoff_false :
    ¬ (∀ G : RegimeGame, ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn xstar (Set.Ioi 0)) := by
  intro h
  obtain ⟨ςt, hςt, hall⟩ := h G0
  have hς : (0 : ℝ) < ςt / 2 := by positivity
  obtain ⟨xstar, h1, -⟩ := hall (ςt / 2) ⟨hς, by linarith⟩ (G0_A3 hς)
  obtain ⟨c, hc, hneg⟩ := gain_neg hς
  exact cutoff_not_survives hneg (xstar c) (h1 c hc).1

theorem proposition_5_unique_false :
    ¬ (∀ G : RegimeGame, ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar : ℝ → ℝ, ∀ c > 0,
        G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
        (∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        (∀ x, G.gain ς c (RegimeGame.cutoff x).1 x = 0 ↔ x = xstar c) ∧
        (∀ x < xstar c, 0 < G.gain ς c (RegimeGame.cutoff x).1 x)) := by
  intro h
  obtain ⟨ςt, hςt, hall⟩ := h G0
  have hς : (0 : ℝ) < ςt / 2 := by positivity
  obtain ⟨xstar, h1⟩ := hall (ςt / 2) ⟨hς, by linarith⟩ (G0_A3 hς)
  obtain ⟨c, hc, hneg⟩ := gain_neg hς
  exact cutoff_not_survives hneg (xstar c) (h1 c hc).1

end ReputationExit.CX

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution :
    ¬ (∀ G : RegimeGame, ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Ioi 0) ∧
        ∀ c > 0, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c) :=
  ReputationExit.CX.proposition_5_false
