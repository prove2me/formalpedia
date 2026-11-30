-- Prove2me | solution 1 for EthierKurtz.ito_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:45:46.63841+00:00
-- url     : https://prove2.me/submissions/718ffb09-6a10-4a83-ad70-41ea1c3484f0

import Mathlib
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_ee.hex_1c.Def_EthierKurtz_HasCrossVariation
import Definitions.hex_9c.hex_3d.Def_EthierKurtz_itoStepSum
import Definitions.hex_36.hex_f8.Def_EthierKurtz_HasContinuousStieltjesIntegral
import Definitions.hex_50.hex_19.Def_EthierKurtz_HasContinuousMartingaleIntegral
import Theorems.hex_cd.hex_a0.Thm_EthierKurtz_ItoV_exists_continuous_stochastic_integral
import Theorems.hex_4a.hex_80.Thm_EthierKurtz_ItoV_isSourceLocalMartingale_add_sub
import Theorems.hex_12.hex_e8.Thm_EthierKurtz_ItoV_exists_quadratic_variation
import Theorems.hex_f5.hex_80.Thm_EthierKurtz_ItoV_exists_riemann_stieltjes
import Theorems.hex_80.hex_c9.Thm_EthierKurtz_ItoV_weighted_quadratic_variation
import Theorems.hex_44.hex_ad.Thm_EthierKurtz_ItoV_pathwise_ito

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Uniform partition step sum `∑_{k<n} H(ks/n) (N((k+1)s/n) - N(ks/n))`. -/
noncomputable def uSum (H N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, H (k * s / n) ω * (N ((k + 1) * s / n) ω - N (k * s / n) ω)

/-- Uniform-partition quadratic variation sum. -/
noncomputable def qvSum (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2

noncomputable def rsSum (g v : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, g ((k : ℝ≥0) * t / n) * (v (((k : ℝ≥0) + 1) * t / n) - v ((k : ℝ≥0) * t / n))

/-- Weighted quadratic-variation sum. -/
noncomputable def wSum (G N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, G ((k : ℝ≥0) * t / n) ω *
    (N (((k : ℝ≥0) + 1) * t / n) ω - N ((k : ℝ≥0) * t / n) ω) ^ 2

lemma denseRange_rat_nnreal : DenseRange (fun q : ℚ => Real.toNNReal q) := by
  have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

theorem exists_cont_integral {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {M H : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω)) (hMa : Adapted ℱ M)
    (hMl : IsSourceLocalMartingale P ℱ M) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHa : Adapted ℱ H) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ Adapted ℱ J ∧
      ∀ s, TendstoInMeasure P (fun n => uSum H M s n) atTop (J s) := by
  obtain ⟨J, h1, h2, h3⟩ :=
    EthierKurtz.ItoV.exists_continuous_stochastic_integral P ℱ hcomplete M H hMc hMa hMl hHc hHa
  exact ⟨J, h1, h2, h3⟩

lemma isSourceLocalMartingale_add_sub {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {M M' : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM'c : ∀ ω, Continuous (fun t => M' t ω)) (hM : IsSourceLocalMartingale P ℱ M)
    (hM' : IsSourceLocalMartingale P ℱ M') :
    IsSourceLocalMartingale P ℱ (fun t ω => M t ω + M' t ω) ∧
      IsSourceLocalMartingale P ℱ (fun t ω => M t ω - M' t ω) := by
  exact EthierKurtz.ItoV.isSourceLocalMartingale_add_sub P ℱ M M' hMc hM'c hM hM'

theorem exists_qv {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 m0}
    (hcomplete : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous (fun t => N t ω)) (hNa : Adapted ℱ N)
    (hNl : IsSourceLocalMartingale P ℱ N) :
    ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s, TendstoInMeasure P (fun n => qvSum N s n) atTop (Q s) := by
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ :=
    EthierKurtz.ItoV.exists_quadratic_variation P ℱ hcomplete N hNc hNa hNl
  exact ⟨Q, h1, h2, h3, h4, h5⟩

theorem exists_rs {g v : ℝ≥0 → ℝ} (hg : Continuous g) (hv : Continuous v)
    (hbv : ∀ T, BoundedVariationOn v (Set.Icc 0 T)) :
    ∃ K : ℝ≥0 → ℝ, Continuous K ∧ ∀ t, Tendsto (fun n => rsSum g v t (2 ^ n)) atTop (𝓝 (K t)) := by
  obtain ⟨K, h1, h2⟩ := EthierKurtz.ItoV.exists_riemann_stieltjes g v hg hv hbv
  exact ⟨K, h1, h2⟩

theorem wqv {P : Measure Ω} [IsProbabilityMeasure P] {N Q G L : ℝ≥0 → Ω → ℝ}
    (hNm : ∀ t, Measurable (N t)) (hGc : ∀ ω, Continuous (fun s => G s ω))
    (hGm : ∀ t, Measurable (G t)) (hQm : ∀ t, Measurable (Q t)) (hQ0 : ∀ ω, Q 0 ω = 0)
    (hqv : ∀ s, TendstoInMeasure P (fun n => qvSum N s n) atTop (Q s)) (t : ℝ≥0)
    (hL : ∀ ω, Tendsto (fun n => rsSum (fun s => G s ω) (fun s => Q s ω) t (2 ^ n)) atTop
      (𝓝 (L t ω))) :
    TendstoInMeasure P (fun n => wSum G N t (2 ^ n)) atTop (L t) := by
  exact EthierKurtz.ItoV.weighted_quadratic_variation P N Q G L hNm hGc hGm hQm hQ0 hqv t hL

end EthierKurtz.ItoAux

namespace EthierKurtz.ItoAux

variable {d : ℕ}

theorem pathwise_ito {f ft : ℝ≥0 → (Fin d → ℝ) → ℝ} {fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ}
    {fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r)) (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i) (fxx t x i j) (x j))
    {x v m : ℝ≥0 → Fin d → ℝ} (hxvm : ∀ s i, x s i = x 0 i + v s i + m s i)
    (hvc : ∀ i, Continuous (fun s => v s i)) (hmc : ∀ i, Continuous (fun s => m s i)) (t : ℝ≥0)
    (hvbv : ∀ i, BoundedVariationOn (fun s => v s i) (Set.Icc 0 t))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {K J : Fin d → ℝ} {L : Fin d → Fin d → ℝ}
    (hK : ∀ i, Tendsto (fun n => ∑ k ∈ range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (v (((k : ℝ≥0) + 1) * t / N n) i - v ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (K i)))
    (hJ : ∀ i, Tendsto (fun n => ∑ k ∈ range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (J i)))
    (hL : ∀ i j, Tendsto (fun n => ∑ k ∈ range (N n),
      fxx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i j *
        ((m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) *
          (m (((k : ℝ≥0) + 1) * t / N n) j - m ((k : ℝ≥0) * t / N n) j))) atTop (𝓝 (L i j)))
    (hQ : ∀ i, ∃ B, ∀ n, ∑ k ∈ range (N n),
      (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) ^ 2 ≤ B) :
    f t (x t) - f 0 (x 0) = (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal)) +
      ∑ i, K i + ∑ i, J i + (1 / 2) * ∑ i, ∑ j, L i j := by
  exact EthierKurtz.ItoV.pathwise_ito f ft fx fxx hf hft hfx hfxx hdt hdx hdxx x v m hxvm hvc hmc t
    hvbv N hN K J L hK hJ hL hQ

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma tim_add {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    (fun i => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f i ω - F ω) (g i ω - G ω)
  have e : f i ω + g i ω - (F ω + G ω) = (f i ω - F ω) + (g i ω - G ω) := by ring
  rw [e] at hω
  linarith [hcon.1, hcon.2]

lemma tim_const_mul {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (c : ℝ) :
    TendstoInMeasure P (fun i ω => c * f i ω) l (fun ω => c * F ω) := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp only [zero_mul]
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    simp [not_le.mpr hε]; exact tendsto_const_nhds
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine (hf (ε / |c|) (by positivity)).congr fun i => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  rw [← mul_sub, abs_mul, div_le_iff₀ hc', mul_comm]

lemma tim_sub {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  have := tim_add hf (tim_const_mul hg (-1))
  simpa [sub_eq_add_neg] using this

lemma tim_const {ι : Type*} {l : Filter ι} (F : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ι => F) l F := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [not_le.mpr hε]; exact tendsto_const_nhds

lemma tim_congr_eventually {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (h : ∀ᶠ i in l, ∀ ω, f i ω = g i ω) :
    TendstoInMeasure P g l F := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  simp only [hi]

/-- A limit in measure of a.e. nonnegative functions is a.e. nonnegative. -/
lemma tim_nonneg [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hpos : ∀ n ω, 0 ≤ f n ω) : ∀ᵐ ω ∂P, 0 ≤ F ω := by
  obtain ⟨ns, -, hns⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto' hω fun n => hpos _ ω

/-- Products with a fixed function preserve convergence in measure (finite measure). -/
lemma tim_mul_left [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (G : Ω → ℝ)
    (hfm : ∀ n, AEStronglyMeasurable (f n) P) (hGm : AEStronglyMeasurable G P)
    (hf : TendstoInMeasure P f atTop F) :
    TendstoInMeasure P (fun n ω => G ω * f n ω) atTop (fun ω => G ω * F ω) := by
  have hm : ∀ n, AEStronglyMeasurable (fun ω => G ω * f n ω) P := fun n => hGm.mul (hfm n)
  rw [exists_seq_tendstoInMeasure_atTop_iff hm]
  intro ns hns
  obtain ⟨ns', hns', h⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [h] with ω hω
  exact tendsto_const_nhds.mul hω

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

lemma eVariationOn_sub_le (f g : ℝ≥0 → ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun x => f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun p => ?_
  calc ∑ i ∈ range p.1, edist (f (p.2.1 (i + 1)) - g (p.2.1 (i + 1))) (f (p.2.1 i) - g (p.2.1 i))
      ≤ ∑ i ∈ range p.1, (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) +
          edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) := Finset.sum_le_sum fun i _ => by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
        have := abs_sub (f (p.2.1 (i + 1)) - f (p.2.1 i)) (g (p.2.1 (i + 1)) - g (p.2.1 i))
        calc |f (p.2.1 (i + 1)) - g (p.2.1 (i + 1)) - (f (p.2.1 i) - g (p.2.1 i))|
            = |(f (p.2.1 (i + 1)) - f (p.2.1 i)) - (g (p.2.1 (i + 1)) - g (p.2.1 i))| := by ring_nf
          _ ≤ _ := this
    _ = _ := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

lemma bv_of_monotone_sub {p q : ℝ≥0 → ℝ} (hp : Monotone p) (hq : Monotone q) {c : ℝ}
    (hc : 0 ≤ c) (T : ℝ≥0) :
    BoundedVariationOn (fun t => c * (p t - q t)) (Set.Icc 0 T) := by
  have hp' : Monotone (fun t => c * p t) := fun a b h => mul_le_mul_of_nonneg_left (hp h) hc
  have hq' : Monotone (fun t => c * q t) := fun a b h => mul_le_mul_of_nonneg_left (hq h) hc
  have hbp : BoundedVariationOn (fun t => c * p t) (Set.Icc 0 T) := by
    have := (hp'.monotoneOn Set.univ).locallyBoundedVariationOn 0 T trivial trivial
    simpa using this
  have hbq : BoundedVariationOn (fun t => c * q t) (Set.Icc 0 T) := by
    have := (hq'.monotoneOn Set.univ).locallyBoundedVariationOn 0 T trivial trivial
    simpa using this
  have hsub : BoundedVariationOn (fun t => c * p t - c * q t) (Set.Icc 0 T) :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbp, hbq⟩) (eVariationOn_sub_le _ _ _)
  have e : (fun t => c * (p t - q t)) = fun t => c * p t - c * q t := funext fun t => by ring
  rw [e]; exact hsub

lemma tim_finset_sum' {P : Measure Ω} {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    {f : κ → ι → Ω → ℝ} {F : κ → Ω → ℝ} (h : ∀ j ∈ s, TendstoInMeasure P (f j) l (F j)) :
    TendstoInMeasure P (fun i ω => ∑ j ∈ s, f j i ω) l (fun ω => ∑ j ∈ s, F j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tim_const (P := P) (l := l) (fun _ => (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tim_add (h a (mem_insert_self a s)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma tim_abs_sub {P : Measure Ω} {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (h : TendstoInMeasure P f l F) :
    TendstoInMeasure P (fun i ω => |f i ω - F ω|) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (h ε hε).congr fun i => ?_
  congr 1; ext ω; simp [Real.dist_eq]


lemma itoStepSum_eq_uSum (W H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun k => H ((k : ℝ≥0) * t / 2 ^ n)) ω = uSum H W t (2 ^ n) ω := by
  unfold EthierKurtz.itoStepSum uSum
  push_cast
  rfl

lemma itoStepSum_eq_rsSum (W H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun k => H ((k : ℝ≥0) * t / 2 ^ n)) ω =
      rsSum (fun s => H s ω) (fun s => W s ω) t (2 ^ n) := by
  unfold EthierKurtz.itoStepSum rsSum
  push_cast
  rfl

lemma tendsto_two_pow : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
  tendsto_atTop_mono (fun _ => (Nat.lt_two_pow_self).le) tendsto_id

end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz.ItoAux

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ito_formula_dev
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (V M X : ℝ≥0 → Ω → Fin d → ℝ)
    (hVcont : ∀ ω i, Continuous (fun t => V t ω i))
    (hVadapt : ∀ i, Adapted ℱ (fun t ω => V t ω i))
    (hVbv : ∀ ω i T, BoundedVariationOn (fun t => V t ω i) (Set.Icc 0 T))
    (hVzero : ∀ ω i, V 0 ω i = 0)
    (hMcont : ∀ ω i, Continuous (fun t => M t ω i))
    (hMadapt : ∀ i, Adapted ℱ (fun t ω => M t ω i))
    (hMlocal : ∀ i, IsSourceLocalMartingale P ℱ (fun t ω => M t ω i))
    (hMzero : ∀ᵐ ω ∂P, ∀ i, M 0 ω i = 0)
    (hXinitial : Measurable[ℱ 0] (X 0))
    (hX : ∀ t ω i, X t ω i = X 0 ω i + V t ω i + M t ω i)
    (f ft : ℝ≥0 → (Fin d → ℝ) → ℝ)
    (fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ)
    (fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x)
      (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r))
      (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i)
      (fxx t x i j) (x j)) :
    ∃ (A L : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
      (J K : ℝ≥0 → Ω → Fin d → ℝ),
      (∀ i j, HasCrossVariation P (fun t ω => M t ω i)
        (fun t ω => M t ω j) (fun t ω => A t ω i j)) ∧
      (∀ ω i j, Continuous (fun t => A t ω i j)) ∧
      (∀ i j, Adapted ℱ (fun t ω => A t ω i j)) ∧
      (∀ ω i j T, BoundedVariationOn (fun t => A t ω i j) (Set.Icc 0 T)) ∧
      (∀ i, HasContinuousStieltjesIntegral (fun t ω => V t ω i)
        (fun t ω => fx t (X t ω) i) (fun t ω => K t ω i)) ∧
      (∀ i, HasContinuousMartingaleIntegral P ℱ (fun t ω => M t ω i)
        (fun t ω => fx t (X t ω) i) (fun t ω => J t ω i)) ∧
      (∀ i j, HasContinuousStieltjesIntegral (fun t ω => A t ω i j)
        (fun t ω => fxx t (X t ω) i j) (fun t ω => L t ω i j)) ∧
      (∀ᵐ ω ∂P, ∀ t, f t (X t ω) - f 0 (X 0 ω) =
        (∫ s in (0 : ℝ)..t.val, ft s.toNNReal (X s.toNNReal ω)) +
        (∑ i, K t ω i) + (∑ i, J t ω i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, L t ω i j) := by
  classical
  -- basic path facts
  have hXc : ∀ ω i, Continuous (fun t => X t ω i) := fun ω i => by
    have e : (fun t => X t ω i) = fun t => X 0 ω i + V t ω i + M t ω i := funext fun t => hX t ω i
    rw [e]; exact (continuous_const.add (hVcont ω i)).add (hMcont ω i)
  have hXcv : ∀ ω, Continuous (fun t => X t ω) := fun ω => continuous_pi fun i => hXc ω i
  have hXa : ∀ t, Measurable[ℱ t] (X t) := by
    intro t
    refine @measurable_pi_lambda Ω (Fin d) (fun _ => ℝ) (ℱ t) _ (X t) fun i => ?_
    have e : (fun ω => X t ω i) = fun ω => X 0 ω i + V t ω i + M t ω i := funext fun ω => hX t ω i
    rw [e]
    have h0 : Measurable[ℱ t] (fun ω => X 0 ω i) :=
      ((measurable_pi_apply i).comp hXinitial).mono (ℱ.mono bot_le) le_rfl
    exact (h0.add (hVadapt i t)).add (hMadapt i t)
  -- integrands
  set Hx : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => fx t (X t ω) i with hHx
  set Hxx : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω => fxx t (X t ω) i j with hHxx
  have hHxc : ∀ i ω, Continuous (fun t => Hx i t ω) := fun i ω =>
    (hfx i).comp (continuous_id.prodMk (hXcv ω))
  have hHxxc : ∀ i j ω, Continuous (fun t => Hxx i j t ω) := fun i j ω =>
    (hfxx i j).comp (continuous_id.prodMk (hXcv ω))
  have hHxa : ∀ i, Adapted ℱ (Hx i) := fun i t =>
    ((hfx i).comp (continuous_const.prodMk continuous_id)).measurable.comp (hXa t)
  have hHxxa : ∀ i j, Adapted ℱ (Hxx i j) := fun i j t =>
    ((hfxx i j).comp (continuous_const.prodMk continuous_id)).measurable.comp (hXa t)
  set Mi : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω => M t ω i with hMi
  -- stochastic integrals
  have hJex : ∀ i, ∃ Ji : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Ji t ω)) ∧ Adapted ℱ Ji ∧
      ∀ s, TendstoInMeasure P (fun n => uSum (Hx i) (Mi i) s n) atTop (Ji s) :=
    fun i => exists_cont_integral hcomplete (fun ω => hMcont ω i) (hMadapt i) (hMlocal i)
      (fun ω => hHxc i ω) (hHxa i)
  choose Ji hJic hJia hJilim using hJex
  -- pathwise Stieltjes integrals against V
  have hKex : ∀ i ω, ∃ Kio : ℝ≥0 → ℝ, Continuous Kio ∧ ∀ t,
      Tendsto (fun n => rsSum (fun s => Hx i s ω) (fun s => V s ω i) t (2 ^ n)) atTop
        (𝓝 (Kio t)) :=
    fun i ω => exists_rs (hHxc i ω) (hVcont ω i) (fun T => hVbv ω i T)
  choose Kio hKioc hKiolim using hKex
  -- quadratic variations of sums and differences
  have hlm : ∀ i j, IsSourceLocalMartingale P ℱ (fun t ω => M t ω i + M t ω j) ∧
      IsSourceLocalMartingale P ℱ (fun t ω => M t ω i - M t ω j) := fun i j =>
    isSourceLocalMartingale_add_sub (fun ω => hMcont ω i) (fun ω => hMcont ω j) (hMlocal i)
      (hMlocal j)
  have hQpex : ∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s, TendstoInMeasure P (fun n => qvSum (fun t ω => M t ω i + M t ω j) s n) atTop (Q s) :=
    fun i j => exists_qv hcomplete (fun ω => (hMcont ω i).add (hMcont ω j))
      (fun t => (hMadapt i t).add (hMadapt j t)) (hlm i j).1
  have hQmex : ∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s, TendstoInMeasure P (fun n => qvSum (fun t ω => M t ω i - M t ω j) s n) atTop (Q s) :=
    fun i j => exists_qv hcomplete (fun ω => (hMcont ω i).sub (hMcont ω j))
      (fun t => (hMadapt i t).sub (hMadapt j t)) (hlm i j).2
  choose Qp hQpc hQpa hQpm hQp0 hQplim using hQpex
  choose Qm hQmc hQma hQmm hQm0 hQmlim using hQmex
  -- pathwise Stieltjes integrals of the Hessian against the QV processes
  have hbvQ : ∀ (Q : ℝ≥0 → ℝ), Monotone Q → ∀ T, BoundedVariationOn Q (Set.Icc 0 T) := by
    intro Q hQ T
    have := (hQ.monotoneOn Set.univ).locallyBoundedVariationOn 0 T trivial trivial
    simpa using this
  have hLpex : ∀ i j ω, ∃ Lio : ℝ≥0 → ℝ, Continuous Lio ∧ ∀ t,
      Tendsto (fun n => rsSum (fun s => Hxx i j s ω) (fun s => Qp i j s ω) t (2 ^ n)) atTop
        (𝓝 (Lio t)) :=
    fun i j ω => exists_rs (hHxxc i j ω) (hQpc i j ω) (hbvQ _ (hQpm i j ω))
  have hLmex : ∀ i j ω, ∃ Lio : ℝ≥0 → ℝ, Continuous Lio ∧ ∀ t,
      Tendsto (fun n => rsSum (fun s => Hxx i j s ω) (fun s => Qm i j s ω) t (2 ^ n)) atTop
        (𝓝 (Lio t)) :=
    fun i j ω => exists_rs (hHxxc i j ω) (hQmc i j ω) (hbvQ _ (hQmm i j ω))
  choose Lp hLpc hLplim using hLpex
  choose Lm hLmc hLmlim using hLmex
  -- the witnesses
  set A : ℝ≥0 → Ω → Fin d → Fin d → ℝ := fun t ω i j => (1 / 4 : ℝ) * (Qp i j t ω - Qm i j t ω)
    with hA
  set L : ℝ≥0 → Ω → Fin d → Fin d → ℝ := fun t ω i j => (1 / 4 : ℝ) * (Lp i j ω t - Lm i j ω t)
    with hL
  set J : ℝ≥0 → Ω → Fin d → ℝ := fun t ω i => Ji i t ω with hJ
  set K : ℝ≥0 → Ω → Fin d → ℝ := fun t ω i => Kio i ω t with hK
  -- algebraic identity for cross products
  have hcross : ∀ i j (s : ℝ≥0) (n : ℕ) (ω : Ω),
      ∑ k ∈ range n, (M (((k : ℝ≥0) + 1) * s / n) ω i - M ((k : ℝ≥0) * s / n) ω i) *
        (M (((k : ℝ≥0) + 1) * s / n) ω j - M ((k : ℝ≥0) * s / n) ω j) =
      (1 / 4 : ℝ) * (qvSum (fun t ω => M t ω i + M t ω j) s n ω -
        qvSum (fun t ω => M t ω i - M t ω j) s n ω) := by
    intro i j s n ω
    unfold qvSum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨A, L, J, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cross variation
    intro i j t
    have h := tim_const_mul (tim_sub ((hQplim i j t).comp tendsto_two_pow)
      ((hQmlim i j t).comp tendsto_two_pow)) (1 / 4 : ℝ)
    refine tim_congr_eventually h (Eventually.of_forall fun m ω => ?_)
    simp only [Function.comp_apply]
    rw [← hcross i j t (2 ^ m) ω]
    push_cast
    rfl
  · intro ω i j
    exact continuous_const.mul ((hQpc i j ω).sub (hQmc i j ω))
  · intro i j t
    exact measurable_const.mul ((hQpa i j t).sub (hQma i j t))
  · intro ω i j T
    exact bv_of_monotone_sub (hQpm i j ω) (hQmm i j ω) (by norm_num) T
  · intro i ω t
    simp only [hK]
    refine (hKiolim i ω t).congr fun n => ?_
    exact (itoStepSum_eq_rsSum (fun t ω => V t ω i) (Hx i) t n ω).symm
  · intro i
    refine ⟨fun ω => hJic i ω, hJia i, fun t => ?_⟩
    refine tim_congr_eventually ((hJilim i t).comp tendsto_two_pow) (Eventually.of_forall fun n ω => ?_)
    simp only [Function.comp_apply]
    exact (itoStepSum_eq_uSum (Mi i) (Hx i) t n ω).symm
  · intro i j ω t
    simp only [hL]
    have h := ((hLplim i j ω t).sub (hLmlim i j ω t)).const_mul (1 / 4 : ℝ)
    refine h.congr fun n => ?_
    refine Eq.trans ?_ (itoStepSum_eq_rsSum (fun t ω => A t ω i j) (Hxx i j) t n ω).symm
    simp only [hA, rsSum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · -- the change of variables identity
    have hMm : ∀ i t, Measurable (fun ω => M t ω i) := fun i t => (hMadapt i t).mono (ℱ.le t) le_rfl
    have hfix : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, f t (X t ω) - f 0 (X 0 ω) =
        (∫ s in (0 : ℝ)..t.val, ft s.toNNReal (X s.toNNReal ω)) +
        (∑ i, K t ω i) + (∑ i, J t ω i) + (1 / 2 : ℝ) * ∑ i, ∑ j, L t ω i j := by
      intro t
      -- weighted cross sums
      set W : Fin d → Fin d → ℕ → Ω → ℝ := fun i j n ω => ∑ k ∈ range (2 ^ n),
        fxx ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) (X ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω) i j *
          ((M (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω i -
            M ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω i) *
          (M (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω j -
            M ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω j)) with hW
      have hWlim : ∀ i j, TendstoInMeasure P (W i j) atTop (fun ω => L t ω i j) := by
        intro i j
        have hp := wqv (N := fun t ω => M t ω i + M t ω j) (Q := Qp i j) (G := Hxx i j)
          (L := fun t ω => Lp i j ω t) (fun s => (hMm i s).add (hMm j s)) (hHxxc i j)
          (fun s => (hHxxa i j s).mono (ℱ.le s) le_rfl) (fun s => (hQpa i j s).mono (ℱ.le s) le_rfl)
          (hQp0 i j) (hQplim i j) t (fun ω => hLplim i j ω t)
        have hm := wqv (N := fun t ω => M t ω i - M t ω j) (Q := Qm i j) (G := Hxx i j)
          (L := fun t ω => Lm i j ω t) (fun s => (hMm i s).sub (hMm j s)) (hHxxc i j)
          (fun s => (hHxxa i j s).mono (ℱ.le s) le_rfl) (fun s => (hQma i j s).mono (ℱ.le s) le_rfl)
          (hQm0 i j) (hQmlim i j) t (fun ω => hLmlim i j ω t)
        have h := tim_const_mul (tim_sub hp hm) (1 / 4 : ℝ)
        refine tim_congr_eventually h (Eventually.of_forall fun n ω => ?_)
        simp only [hW, wSum]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      -- the error sequence
      set E : ℕ → Ω → ℝ := fun n ω =>
        ∑ i, |uSum (Hx i) (Mi i) t (2 ^ n) ω - J t ω i| +
        ∑ i, ∑ j, |W i j n ω - L t ω i j| +
        ∑ i, |qvSum (fun t ω => M t ω i + M t ω i) t (2 ^ n) ω - Qp i i t ω| with hE
      have hElim : TendstoInMeasure P E atTop (fun _ => 0) := by
        have h1 := tim_finset_sum' (Finset.univ : Finset (Fin d))
          (fun i _ => tim_abs_sub ((hJilim i t).comp tendsto_two_pow))
        have h2 := tim_finset_sum' (Finset.univ : Finset (Fin d))
          (fun i _ => tim_finset_sum' (Finset.univ : Finset (Fin d))
            (fun j _ => tim_abs_sub (hWlim i j)))
        have h3 := tim_finset_sum' (Finset.univ : Finset (Fin d))
          (fun i _ => tim_abs_sub ((hQplim i i t).comp tendsto_two_pow))
        have := tim_add (tim_add h1 h2) h3
        simpa using this
      obtain ⟨ns, hns, hae⟩ := hElim.exists_seq_tendsto_ae
      filter_upwards [hae] with ω hω
      have hEnn : ∀ n, 0 ≤ ∑ i, |uSum (Hx i) (Mi i) t (2 ^ n) ω - J t ω i| ∧
          0 ≤ ∑ i, ∑ j, |W i j n ω - L t ω i j| ∧
          0 ≤ ∑ i, |qvSum (fun t ω => M t ω i + M t ω i) t (2 ^ n) ω - Qp i i t ω| := fun n =>
        ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
          Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
      have hsq : ∀ (a : ℕ → ℝ) (c : ℝ), (∀ k, |a k - c| ≤ E (ns k) ω) →
          Tendsto a atTop (𝓝 c) := by
        intro a c hac
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hω
        rw [Real.norm_eq_abs]; exact hac k
      have hJc : ∀ i, Tendsto (fun k => uSum (Hx i) (Mi i) t (2 ^ ns k) ω) atTop (𝓝 (J t ω i)) := by
        intro i
        refine hsq _ _ fun k => ?_
        have h1 := Finset.single_le_sum (f := fun i => |uSum (Hx i) (Mi i) t (2 ^ ns k) ω - J t ω i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ i)
        have := hEnn (ns k)
        simp only [hE]; linarith
      have hWc : ∀ i j, Tendsto (fun k => W i j (ns k) ω) atTop (𝓝 (L t ω i j)) := by
        intro i j
        refine hsq _ _ fun k => ?_
        have h1 := Finset.single_le_sum (f := fun j => |W i j (ns k) ω - L t ω i j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        have h2 := Finset.single_le_sum (f := fun i => ∑ j, |W i j (ns k) ω - L t ω i j|)
          (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have := hEnn (ns k)
        simp only [hE]; linarith
      have hQc : ∀ i, Tendsto (fun k => qvSum (fun t ω => M t ω i + M t ω i) t (2 ^ ns k) ω) atTop
          (𝓝 (Qp i i t ω)) := by
        intro i
        refine hsq _ _ fun k => ?_
        have h1 := Finset.single_le_sum
          (f := fun i => |qvSum (fun t ω => M t ω i + M t ω i) t (2 ^ ns k) ω - Qp i i t ω|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ i)
        have := hEnn (ns k)
        simp only [hE]; linarith
      have hNlim : Tendsto (fun k => 2 ^ ns k) atTop atTop :=
        tendsto_two_pow.comp hns.tendsto_atTop
      refine pathwise_ito hf hft hfx hfxx hdt hdx hdxx (x := fun s => X s ω) (v := fun s => V s ω)
        (m := fun s => M s ω) (fun s i => hX s ω i) (fun i => hVcont ω i) (fun i => hMcont ω i) t
        (fun i => hVbv ω i t) hNlim (K := fun i => K t ω i) (J := fun i => J t ω i)
        (L := fun i j => L t ω i j) (fun i => ?_) (fun i => ?_) (fun i j => ?_) (fun i => ?_)
      · exact (hKiolim i ω t).comp hns.tendsto_atTop
      · exact hJc i
      · exact hWc i j
      · obtain ⟨B, hB⟩ := (hQc i).bddAbove_range
        refine ⟨B / 4, fun n => ?_⟩
        have := hB ⟨n, rfl⟩
        simp only at this
        unfold qvSum at this
        have e : ∀ k ∈ range (2 ^ ns n),
            (M (((k : ℝ≥0) + 1) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i +
              M (((k : ℝ≥0) + 1) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i -
              (M ((k : ℝ≥0) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i +
                M ((k : ℝ≥0) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i)) ^ 2 =
            4 * (M (((k : ℝ≥0) + 1) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i -
              M ((k : ℝ≥0) * t / ((2 ^ ns n : ℕ) : ℝ≥0)) ω i) ^ 2 := fun k _ => by ring
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at this
        linarith
    have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, f (Real.toNNReal q) (X (Real.toNNReal q) ω) - f 0 (X 0 ω) =
        (∫ s in (0 : ℝ)..(Real.toNNReal q).val, ft s.toNNReal (X s.toNNReal ω)) +
        (∑ i, K (Real.toNNReal q) ω i) + (∑ i, J (Real.toNNReal q) ω i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, L (Real.toNNReal q) ω i j := by
      rw [ae_all_iff]; intro q; exact hfix _
    filter_upwards [hall] with ω hω
    have hLc : Continuous (fun t : ℝ≥0 => f t (X t ω) - f 0 (X 0 ω)) :=
      (hf.comp (continuous_id.prodMk (hXcv ω))).sub continuous_const
    have hint : Continuous (fun s : ℝ => ft s.toNNReal (X s.toNNReal ω)) :=
      hft.comp (continuous_real_toNNReal.prodMk ((hXcv ω).comp continuous_real_toNNReal))
    have hIc : Continuous (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..t.val, ft s.toNNReal (X s.toNNReal ω)) :=
      (intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable a b) 0).comp
        NNReal.continuous_coe
    have hRc : Continuous (fun t : ℝ≥0 =>
        (∫ s in (0 : ℝ)..t.val, ft s.toNNReal (X s.toNNReal ω)) + (∑ i, K t ω i) +
          (∑ i, J t ω i) + (1 / 2 : ℝ) * ∑ i, ∑ j, L t ω i j) := by
      refine ((hIc.add ?_).add ?_).add (continuous_const.mul ?_)
      · exact continuous_finsetSum _ fun i _ => hKioc i ω
      · exact continuous_finsetSum _ fun i _ => hJic i ω
      · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hLpc i j ω).sub (hLmc i j ω))
    have heq := Continuous.ext_on denseRange_rat_nnreal hLc hRc (by
      rintro _ ⟨q, rfl⟩; exact hω q)
    intro t
    exact congrFun heq t

end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter EthierKurtz
open scoped NNReal ENNReal Topology BigOperators

/-- Full time-dependent multidimensional Ito formula for continuous local
martingales plus adapted finite variation. Derivative witnesses express exactly
C^{1,2}; the time derivative at zero is one-sided. All four terms are retained.
Integral/bracket witnesses are conclusions, not extra restrictions on X. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (V M X : ℝ≥0 → Ω → Fin d → ℝ)
    (hVcont : ∀ ω i, Continuous (fun t => V t ω i))
    (hVadapt : ∀ i, Adapted ℱ (fun t ω => V t ω i))
    (hVbv : ∀ ω i T, BoundedVariationOn (fun t => V t ω i) (Set.Icc 0 T))
    (hVzero : ∀ ω i, V 0 ω i = 0)
    (hMcont : ∀ ω i, Continuous (fun t => M t ω i))
    (hMadapt : ∀ i, Adapted ℱ (fun t ω => M t ω i))
    (hMlocal : ∀ i, IsSourceLocalMartingale P ℱ (fun t ω => M t ω i))
    (hMzero : ∀ᵐ ω ∂P, ∀ i, M 0 ω i = 0)
    (hXinitial : Measurable[ℱ 0] (X 0))
    (hX : ∀ t ω i, X t ω i = X 0 ω i + V t ω i + M t ω i)
    (f ft : ℝ≥0 → (Fin d → ℝ) → ℝ)
    (fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ)
    (fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x)
      (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r))
      (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i)
      (fxx t x i j) (x j)) :
    ∃ (A L : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
      (J K : ℝ≥0 → Ω → Fin d → ℝ),
      (∀ i j, HasCrossVariation P (fun t ω => M t ω i)
        (fun t ω => M t ω j) (fun t ω => A t ω i j)) ∧
      (∀ ω i j, Continuous (fun t => A t ω i j)) ∧
      (∀ i j, Adapted ℱ (fun t ω => A t ω i j)) ∧
      (∀ ω i j T, BoundedVariationOn (fun t => A t ω i j) (Set.Icc 0 T)) ∧
      (∀ i, HasContinuousStieltjesIntegral (fun t ω => V t ω i)
        (fun t ω => fx t (X t ω) i) (fun t ω => K t ω i)) ∧
      (∀ i, HasContinuousMartingaleIntegral P ℱ (fun t ω => M t ω i)
        (fun t ω => fx t (X t ω) i) (fun t ω => J t ω i)) ∧
      (∀ i j, HasContinuousStieltjesIntegral (fun t ω => A t ω i j)
        (fun t ω => fxx t (X t ω) i j) (fun t ω => L t ω i j)) ∧
      (∀ᵐ ω ∂P, ∀ t, f t (X t ω) - f 0 (X 0 ω) =
        (∫ s in (0 : ℝ)..t.val, ft s.toNNReal (X s.toNNReal ω)) +
        (∑ i, K t ω i) + (∑ i, J t ω i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, L t ω i j) :=
  EthierKurtz.ItoAux.ito_formula_dev P ℱ hcomplete V M X hVcont hVadapt hVbv hVzero hMcont hMadapt
    hMlocal hMzero hXinitial hX f ft fx fxx hf hft hfx hfxx hdt hdx hdxx
