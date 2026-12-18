-- Prove2me | solution 1 for ReputationExit.idsds_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:27.369041+00:00
-- url     : https://prove2.me/submissions/f063c7f9-c933-4a00-995b-2ede27b825e9

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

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

-- ===== part T2K =====


namespace ReputationExit.T2K

open MeasureTheory Set Filter

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma attackMass_mono (hA3 : G.Assumption3 ς) (π π' : AttackProfile) (h : ∀ x, π.1 x ≤ π'.1 x)
    (θ : ℝ) : G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ := by
  have hqpos : ∀ x, 0 < G.q x := hA3.2.2.1
  have hqi : Integrable G.q := hA3.2.2.2.2.2.2.1
  unfold RegimeGame.attackMass
  have hint : ∀ ρ : AttackProfile, Integrable (fun e => ρ.1 (θ + ς * e) * G.q e) := fun ρ =>
    hqi.bdd_mul (c := 1)
      ((ρ.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable)
      (Eventually.of_forall (fun e => by
        have := ρ.2.2 (θ + ς * e)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2))
  exact integral_mono (hint π) (hint π') (fun e =>
    mul_le_mul_of_nonneg_right (h _) (hqpos e).le)

lemma gain_mono (hς : 0 < ς) (hA3 : G.Assumption3 ς) {c : ℝ} (hc : -1 ≤ c)
    (π π' : AttackProfile) (h : ∀ x, π.1 x ≤ π'.1 x) (x : ℝ) :
    G.gain ς c π.1 x ≤ G.gain ς c π'.1 x := by
  have hqm : Measurable G.q := hA3.1.measurable
  have hpos : ∀ θ, 0 ≤ G.postDensity ς x θ := fun θ =>
    (hA3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x θ).le
  have hpd := P5.pd_int G hς hA3 x
  have hS := T2G.fail_meas G (ς := ς) π hqm
  have hS' := T2G.fail_meas G (ς := ς) π' hqm
  rw [P5.gain_eq G hς hA3 c _ x hS, P5.gain_eq G hς hA3 c _ x hS']
  have hI : ∀ (S : Set ℝ), MeasurableSet S →
      (∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) =
        ∫ θ in S, G.postDensity ς x θ := by
    intro S hSm
    rw [← integral_indicator hSm]; congr 1; funext θ
    by_cases hθ : θ ∈ S <;> simp [Set.indicator, hθ]
  rw [hI _ hS, hI _ hS']
  have : ∫ θ in {θ' | θ' < G.attackMass ς π.1 θ'}, G.postDensity ς x θ ≤
      ∫ θ in {θ' | θ' < G.attackMass ς π'.1 θ'}, G.postDensity ς x θ :=
    setIntegral_mono_set hpd.integrableOn (Eventually.of_forall hpos)
      (Eventually.of_forall (fun θ hθ => lt_of_lt_of_le hθ (attackMass_mono G hA3 π π' h θ)))
  have hc' : 0 ≤ 1 + c := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hc']

end

end ReputationExit.T2K

namespace ReputationExit

open MeasureTheory Set Filter

theorem idsds_step_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : -1 ≤ c) (k : ℕ) :
    (∀ ℓ : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x < ℓ, π.1 x = 1) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        0 < G.gain ς c (RegimeGame.cutoff ℓ).1 x → π.1 x = 1) ∧
    (∀ u : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x, u ≤ x → π.1 x = 0) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        G.gain ς c (RegimeGame.cutoff u).1 x < 0 → π.1 x = 0) := by
  constructor
  · intro ℓ hℓ π hπ x hx
    refine (hπ.2 x).2 (fun π' hπ' => lt_of_lt_of_le hx ?_)
    refine T2K.gain_mono G hς hA3 hc _ _ (fun y => ?_) x
    simp only [RegimeGame.cutoff, Set.indicator, Set.mem_Iio]
    split_ifs with hy
    · exact (hℓ π' hπ' y hy).symm.le
    · exact (π'.2.2 y).1
  · intro u hu π hπ x hx
    refine (hπ.2 x).1 (fun π' hπ' => lt_of_le_of_lt ?_ hx)
    refine T2K.gain_mono G hς hA3 hc _ _ (fun y => ?_) x
    simp only [RegimeGame.cutoff, Set.indicator, Set.mem_Iio]
    split_ifs with hy
    · exact (π'.2.2 y).2
    · exact (hu π' hπ' y (not_lt.1 hy)).le

end ReputationExit

open ReputationExit MeasureTheory Set Filter in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : -1 ≤ c) (k : ℕ) :
    (∀ ℓ : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x < ℓ, π.1 x = 1) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        0 < G.gain ς c (RegimeGame.cutoff ℓ).1 x → π.1 x = 1) ∧
    (∀ u : ℝ, (∀ π ∈ G.undominated ς c k, ∀ x, u ≤ x → π.1 x = 0) →
      ∀ π ∈ G.undominated ς c (k + 1), ∀ x,
        G.gain ς c (RegimeGame.cutoff u).1 x < 0 → π.1 x = 0) :=
  ReputationExit.idsds_step_main G hς hA3 hc k
