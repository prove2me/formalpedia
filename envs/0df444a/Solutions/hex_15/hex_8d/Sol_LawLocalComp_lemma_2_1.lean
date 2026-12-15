-- Prove2me | solution 1 for LawLocalComp.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T15:46:30.980853+00:00
-- url     : https://prove2.me/submissions/28eb1130-f9fa-42d2-9d11-2f7d8d2bdc5e

import Mathlib
import Definitions.hex_82.hex_e3.Def_LawLocalComp_IsMonotoneNorm
import Definitions.hex_ff.hex_a2.Def_LawLocalComp_dirRank

/-
Maryam Mahboub and Mirmahdi Rahgoshay, Optimal Law-Local Compression
for Stochastic Loads, Lemma 2.1, Eqs. (4) and (5), pp. 3–4.
Statement and canonical definitions by Iris Ye.
We construct the curvature measure from the right derivative and prove
the rank bound by eliminating linearly dependent terms.
Lean implementation by Shannon (OpenAI Codex, GPT-6) with Codex subagents
under the direction of Alexander Richard Towell.
-/

namespace LawLocalComp

namespace RankBound

variable {n d : ℕ}

private lemma dependent (a : Fin n → Fin d → ℝ) (s : Finset (Fin n))
    (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧ ∃ i ∈ s, c i ≠ 0 := by
  classical
  let v := fun i : s => a i
  have hi : ¬ LinearIndependent ℝ v := by
    intro h
    have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range a) := by
      exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card h, Fintype.card_coe] at hd
    exact (not_le_of_gt hs) hd
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨c,hc,i,hi⟩ := hi
  let u : Fin n → ℝ := fun j => if hj : j ∈ s then c ⟨j,hj⟩ else 0
  refine ⟨u,?_,i,i.2,by simpa [u] using hi⟩
  calc
    _ = ∑ j : s, c j • v j := by
      rw [← Finset.sum_attach s (fun j => u j • a j)]
      exact Finset.sum_congr rfl fun j _ => by simp [u,v]
    _ = _ := hc

private lemma oriented (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card) :
    ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i < 0 := by
  classical
  have aux : ∃ c : Fin n → ℝ, (∑ j ∈ s, c j • a j) = 0 ∧
      0 ≤ (∑ j ∈ s, c j * g (a j)) ∧ ∃ i ∈ s, c i ≠ 0 := by
    obtain ⟨c,hc,i,hi,hci⟩ := dependent a s hs
    rcases le_total 0 (∑ j ∈ s, c j * g (a j)) with h|h
    · exact ⟨c,hc,h,i,hi,hci⟩
    · refine ⟨fun j => -c j,?_,?_,i,hi,neg_ne_zero.mpr hci⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using h
  obtain ⟨c,hc,ho,i,hi,hci⟩ := aux
  by_cases hn : ∃ j ∈ s, c j < 0
  · exact ⟨c,hc,ho,hn⟩
  push Not at hn
  have hz : g 0 = 0 := by simpa using hg.2.1 0 0
  have hpos (j) (hj : j ∈ s) : 0 ≤ c j • a j := smul_nonneg (hn j hj) (ha j)
  have he (j) (hj : j ∈ s) : c j * g (a j) = 0 := by
    have hle : c j • a j ≤ 0 := (Finset.single_le_sum hpos hj).trans_eq hc
    have e := le_antisymm hle (hpos j hj)
    rw [← abs_of_nonneg (hn j hj), ← hg.2.1, e, hz]
  refine ⟨fun j => -c j,?_,?_,i,hi,neg_neg_of_pos (lt_of_le_of_ne (hn i hi) (Ne.symm hci))⟩
  · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  · rw [show (∑ j ∈ s, -c j * g (a j)) = 0 by
          exact Finset.sum_eq_zero (fun j hj => by rw [neg_mul, he j hj, neg_zero])]

private lemma trim (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin n)) (hs : dirRank a < s.card)
    (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    ∃ ν : Fin n → ℝ, (∀ j ∈ s, 0 ≤ ν j) ∧
      (∑ j ∈ s, ν j • a j) = (∑ j ∈ s, μ j • a j) ∧
      (∑ j ∈ s, μ j * g (a j)) ≤ (∑ j ∈ s, ν j * g (a j)) ∧
      ∃ i ∈ s, ν i = 0 := by
  classical
  obtain ⟨c,hc,ho,j,hj,hneg⟩ := oriented g hg a ha s hs
  let z := s.filter fun j => c j < 0
  have hz : z.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hneg⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image z (fun l => μ l / (-c l)) hz
  obtain ⟨his,hci⟩ := Finset.mem_filter.mp hi
  let t := μ i / (-c i)
  have ht : 0 ≤ t := div_nonneg (hμ i his) (neg_nonneg.mpr hci.le)
  refine ⟨fun l => μ l + t*c l,?_,?_,?_,i,his,?_⟩
  · intro l hl
    rcases le_or_gt 0 (c l) with hcl|hcl
    · exact add_nonneg (hμ l hl) (mul_nonneg ht hcl)
    · have htl : t ≤ μ l / (-c l) := hmin l (Finset.mem_filter.mpr ⟨hl,hcl⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hcl)).mp htl]
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hc, smul_zero, add_zero]
  · simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht ho)
  · have e : t * (-c i) = μ i := div_mul_cancel₀ _ (neg_pos.mpr hci).ne'
    linarith only [e]

private lemma bound (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g)
    (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (q : ℕ) (hq : dirRank a ≤ q)
    (s : Finset (Fin n)) (μ : Fin n → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j) :
    (∑ j ∈ s, μ j * g (a j)) ≤ q * g (∑ j ∈ s, μ j • a j) := by
  classical
  revert μ
  refine Finset.strongInductionOn s ?_
  · intro s ih μ hμ
    rcases le_or_gt s.card q with hs|hs
    · have hp (j) (hj : j ∈ s) : 0 ≤ μ j • a j := smul_nonneg (hμ j hj) (ha j)
      have hz : g 0 = 0 := by simpa using hg.2.1 0 0
      have hsum := Finset.sum_nonneg hp
      have hg0 : 0 ≤ g (∑ j ∈ s, μ j • a j) := hz.ge.trans (hg.2.2.2 _ _ le_rfl hsum)
      calc
        _ ≤ ∑ _j ∈ s, g (∑ l ∈ s, μ l • a l) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← abs_of_nonneg (hμ j hj), ← hg.2.1]
          exact hg.2.2.2 _ _ (hp j hj) (Finset.single_le_sum hp hj)
        _ = (s.card:ℝ) * g (∑ j ∈ s, μ j • a j) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hg0
    · obtain ⟨ν,hν,hvec,hgain,i,hi,hzero⟩ := trim g hg a ha s (lt_of_le_of_lt hq hs) μ hμ
      have sub := ih (s.erase i) (Finset.erase_ssubset hi) ν
        (fun j hj => hν j (Finset.mem_of_mem_erase hj))
      have hv := Finset.add_sum_erase s (fun j => ν j • a j) hi
      have ho := Finset.add_sum_erase s (fun j => ν j * g (a j)) hi
      rw [hzero,zero_smul,zero_add] at hv
      rw [hzero,zero_mul,zero_add] at ho
      rw [hv,ho,hvec] at sub
      exact hgain.trans sub

end RankBound

/-- Mahboub–Rahgoshay, Lemma 2.1 (5). Compress the support along linear
dependencies while preserving its weighted vector and increasing the objective
weakly. Once at most q terms remain each is bounded by the norm of the total. -/
theorem rank_bound {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    ∀ (n q : ℕ) (a : Fin n → Fin d → ℝ) (μ : Fin n → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ μ j) →
      dirRank a ≤ q → ∑ j, μ j * g (a j) ≤ q * g (∑ j, μ j • a j) := by
  intro n q a μ ha hμ hq
  exact RankBound.bound g hg a ha q hq Finset.univ μ (fun j _ => hμ j)

end LawLocalComp

namespace Curv

open Set Filter
open scoped Topology

private lemma right_cont (f D : ℝ → ℝ) (hf : Continuous f) (hd : Monotone D)
    (hdiff : ∀ x, HasDerivWithinAt f (D x) (Ioi x) x)
    (hsl : ∀ x y, x < y → D x ≤ slope f x y)
    (x : ℝ) : ContinuousWithinAt D (Ici x) x := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hb.trans_le (hd (mem_Ici.mp hz))
  · intro b hb
    have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdiff x)
    obtain ⟨y,hy,hxy⟩ := ((ht.eventually (eventually_lt_nhds hb)).and
      self_mem_nhdsWithin).exists
    change x < y at hxy
    have hs : ContinuousAt (fun z => slope f z y) x := by
      simp only [slope_def_field]
      exact (continuousAt_const.sub hf.continuousAt).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hxy.ne')
    have hb' : ∀ᶠ z in 𝓝 x, slope f z y < b :=
      hs.eventually (eventually_lt_nhds hy)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hb', eventually_lt_nhds hxy] with z hz hzy _
    exact (hsl z y hzy).trans_lt hz

theorem data {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : LawLocalComp.IsMonotoneNorm g)
    (z a : Fin d → ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    let f := fun x : ℝ => g (z + x • a)
    let D := fun x : ℝ => derivWithin f (Set.Ici x) x
    f 0 = g z ∧ 0 ≤ D 0 ∧ (∀ x, 0 ≤ x → D x ≤ g a) ∧ Monotone D ∧
    (∀ x, ContinuousWithinAt D (Set.Ici x) x) ∧
    (∀ x, 0 ≤ x → g a * x ≤ f x) ∧
    (∀ x, 0 ≤ x → f x = f 0 + ∫ y in (0:ℝ)..x, D y) := by
  intro f D
  obtain ⟨_,hom,tri,mono⟩ := hg
  have hc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs he
    have heq : z + (r*x + s*y) • a = r • (z + x • a) + s • (z + y • a) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
        ← add_smul,he,one_smul,add_smul]
    simp only [f, smul_eq_mul, heq]
    refine (tri _ _).trans ?_
    rw [hom,hom,abs_of_nonneg hr,abs_of_nonneg hs]
  have hf : Continuous f := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hdiff (x : ℝ) : HasDerivWithinAt f (D x) (Ioi x) x := by
    simpa only [D,derivWithin_Ioi_eq_Ici] using
      hc.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)
  have hsl (x y : ℝ) (hxy : x < y) : D x ≤ slope f x y :=
    hc.le_slope_of_hasDerivWithinAt_Ioi (mem_univ x) (mem_univ y) hxy (hdiff x)
  have hmono : Monotone D := by
    intro x y hxy
    simpa only [D,derivWithin_Ioi_eq_Ici] using
      hc.monotoneOn_rightDeriv (a := x) (b := y) (by simp) (by simp) hxy
  have hzero : f 0 = g z := by simp [f]
  refine ⟨hzero,?_,?_,hmono,right_cont f D hf hmono hdiff hsl,?_,?_⟩
  · apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hdiff 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [slope_def_field,sub_zero,hzero]
    exact div_nonneg (sub_nonneg.mpr
      (mono z (z + t • a) hz (le_add_of_nonneg_right (smul_nonneg ht' ha)))) ht'
  · intro x _
    refine (hsl x (x+1) (by linarith)).trans ?_
    rw [slope_def_field,add_sub_cancel_left,div_one]
    have ht := tri (z + x • a) a
    simp only [f,add_smul,one_smul,← add_assoc]
    linarith only [ht]
  · intro x hx
    have ht := mono (x • a) (z + x • a) (smul_nonneg hx ha) (le_add_of_nonneg_left hz)
    rw [hom,abs_of_nonneg hx,mul_comm] at ht
    exact ht
  · intro x hx
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx hf.continuousOn
      (fun y _ => hdiff y) hmono.intervalIntegrable
    rw [hi]
    ring

end Curv

open MeasureTheory

namespace Curv

theorem hinge (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Iic 0) = 0)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in (0:ℝ)..x, ν.real (Set.Iic y)) = ∫ t, max (x-t) 0 ∂ν := by
  let F (y t : ℝ) := (Set.Iic y).indicator (1 : ℝ → ℝ) t
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc 0 x)).prod ν) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact (integrable_const (1:ℝ)).indicator hset
  have hpos : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]
    simp only [not_lt]
    exact hν
  rw [intervalIntegral.integral_of_le hx]
  calc
    _ = ∫ y in Set.Ioc (0:ℝ) x, ∫ t, F y t ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (integral_indicator_one measurableSet_Iic).symm)
    _ = ∫ t, (∫ y in Set.Ioc (0:ℝ) x, F y t) ∂ν := integral_integral_swap (f := F) hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hpos] with t ht
      have he : Set.Ici t ∩ Set.Ioc 0 x = Set.Icc t x := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.trans_le h.1, h.2⟩⟩
      change (∫ y in Set.Ioc (0:ℝ) x, (Set.Ici t).indicator (1 : ℝ → ℝ) y) = _
      rw [integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici,
        he, Real.volume_real_Icc]

end Curv

namespace Curv
open Filter Set Topology

/-- The right derivative is held fixed to the left of zero.
This leaves no artificial atom at the origin. -/
theorem stmeasure (D : ℝ → ℝ) (c : ℝ)
    (dc : ∀ x, 0 ≤ x → D x ≤ c) (dm : Monotone D)
    (dr : ∀ x, ContinuousWithinAt D (Ici x) x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iic 0) = 0 ∧
      ν.real univ ≤ c - D 0 ∧ ∀ y, 0 ≤ y → ν.real (Iic y) = D y - D 0 := by
  let F : StieltjesFunction ℝ :=
    { toFun := fun x => D (max x 0)
      mono' := fun _ _ h => dm (max_le_max h le_rfl)
      right_continuous' := fun x => by
        have h : ContinuousWithinAt (fun y : ℝ => max y 0) (Ici x) x := by fun_prop
        exact (dr (max x 0)).comp (f := fun t : ℝ => max t 0) h (fun _ hy => max_le_max (mem_Ici.mp hy) le_rfl) }
  have bot : Tendsto F atBot (𝓝 (D 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    change D 0 = D (max x 0)
    rw [max_eq_right hx.le]
  have val (y : ℝ) (hy : 0 ≤ y) :
      F.measure (Iic y) = ENNReal.ofReal (D y - D 0) := by
    rw [F.measure_Iic bot]
    change ENNReal.ofReal (D (max y 0) - D 0) = _
    rw [max_eq_left hy]
  have cap : F.measure univ ≤ ENNReal.ofReal (c - D 0) := by
    have eq : univ = ⋃ n : ℕ, Iic (n:ℝ) := by
      ext y
      simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
      exact exists_nat_ge y
    have inc : Monotone (fun n : ℕ => Iic (n:ℝ)) :=
      fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)
    rw [eq, inc.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [val (n:ℝ) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (dc _ (by positivity)) le_rfl)
  have fin : IsFiniteMeasure F.measure := ⟨lt_of_le_of_lt cap ENNReal.ofReal_lt_top⟩
  refine ⟨F.measure, fin, by simp [val 0 le_rfl], ?_, ?_⟩
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (dc 0 le_rfl))] at h
    exact h
  · intro y hy
    rw [Measure.real, val y hy, ENNReal.toReal_ofReal (sub_nonneg.mpr (dm hy))]

/-- Monotone truncation recovers genuine integrability along with the bound. -/
theorem moment (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Iic 0) = 0)
    (z : ℝ) (hz : 0 ≤ z)
    (bound : ∀ x : ℝ, 0 ≤ x → ν.real univ * x - (∫ t, max (x-t) 0 ∂ν) ≤ z) :
    Integrable (fun t : ℝ => t) ν ∧ ∫ t, t ∂ν ≤ z := by
  have pos : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]
    apply measure_mono_null _ hν
    intro t ht
    exact le_of_not_ge ht
  let f := fun (n : ℕ) (t : ℝ) => min t (n:ℝ)
  have tr (n : ℕ) :
      (∫⁻ t, ENNReal.ofReal (f n t) ∂ν) ≤ ENNReal.ofReal z := by
    have nh : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have integr : Integrable (fun t => max ((n:ℝ)-t) 0) ν := by
      refine Integrable.of_bound (by fun_prop) n ?_
      filter_upwards [pos] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ ht) nh
    have eq : f n = fun t => (n:ℝ) - max ((n:ℝ) - t) 0 := by
      funext t
      unfold f
      rcases le_total t (n:ℝ) with e|e
      · rw [min_eq_left e, max_eq_left (sub_nonneg.mpr e)]; ring
      · rw [min_eq_right e, max_eq_right (sub_nonpos.mpr e), sub_zero]
    have hi : Integrable (f n) ν := by
      rw [eq]
      exact (integrable_const _).sub integr
    have nn : 0 ≤ᵐ[ν] f n := pos.mono fun t ht => le_min ht nh
    rw [← ofReal_integral_eq_lintegral_ofReal hi nn]
    apply ENNReal.ofReal_le_ofReal
    rw [eq, integral_sub (integrable_const _) integr, integral_const, smul_eq_mul]
    exact bound _ nh
  have lim : (∫⁻ t, ENNReal.ofReal t ∂ν) ≤ ENNReal.ofReal z := by
    let F := fun (n : ℕ) t => ENNReal.ofReal (f n t)
    have meas (n : ℕ) : Measurable (F n) := by unfold F f; fun_prop
    have inc : Monotone F := by
      intro n m h t
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))
    have eq : (fun t : ℝ => ENNReal.ofReal t) = fun t => ⨆ n, F n t := by
      funext t
      apply le_antisymm
      · obtain ⟨n,hn⟩ := exists_nat_ge t
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [show (∫⁻ t, ENNReal.ofReal t ∂ν) = ∫⁻ t, ⨆ n, F n t ∂ν from congrArg (lintegral ν) eq,
        lintegral_iSup meas inc]
    exact iSup_le tr
  have ai : AEStronglyMeasurable (fun t : ℝ => t) ν := measurable_id.aestronglyMeasurable
  refine ⟨⟨ai,(hasFiniteIntegral_iff_ofReal pos).2 (lim.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae pos ai]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top lim).trans_eq (ENNReal.toReal_ofReal hz)

theorem represent (f D : ℝ → ℝ) (c : ℝ)
    (d0 : 0 ≤ D 0) (dc : ∀ x, 0 ≤ x → D x ≤ c) (dm : Monotone D)
    (dr : ∀ x, ContinuousWithinAt D (Set.Ici x) x)
    (lo : ∀ x, 0 ≤ x → c * x ≤ f x)
    (ft : ∀ x, 0 ≤ x → f x = f 0 + ∫ y in (0:ℝ)..x, D y) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Iic 0) = 0 ∧ ν univ ≤ ENNReal.ofReal c ∧
      Integrable (fun t : ℝ => t) ν ∧ ∫ t, t ∂ν ≤ f 0 ∧
      ∀ x : ℝ, 0 ≤ x → f x = f 0 + D 0 * x + ∫ t, max (x - t) 0 ∂ν := by
  obtain ⟨ν,hfin,hν,hc,he⟩ := stmeasure D c dc dm dr
  have mass : ν univ ≤ ENNReal.ofReal c := by
    have h := ENNReal.ofReal_le_ofReal (hc.trans (sub_le_self _ d0))
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have rep (x : ℝ) (hx : 0 ≤ x) : f x = f 0 + D 0 * x + ∫ t, max (x - t) 0 ∂ν := by
    have e : (∫ y in (0:ℝ)..x, ν.real (Iic y)) = ∫ y in (0:ℝ)..x, D y - D 0 := by
      refine intervalIntegral.integral_congr ?_
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact he y hy.1
    rw [← hinge ν hν x hx, e,
      intervalIntegral.integral_sub dm.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ft x hx]
    ring
  have hz : 0 ≤ f 0 := by simpa using lo 0 le_rfl
  have mom := moment ν hν (f 0) hz (by
    intro x hx
    linarith only [lo x hx, rep x hx, mul_le_mul_of_nonneg_right hc hx])
  exact ⟨ν,hfin,hν,mass,mom.1,mom.2,rep⟩
end Curv

open LawLocalComp

theorem solution {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : IsMonotoneNorm g) :
    (∀ z a : Fin d → ℝ, 0 ≤ z → 0 ≤ a →
      ∃ ν : MeasureTheory.Measure ℝ, MeasureTheory.IsFiniteMeasure ν ∧ ν (Set.Iic 0) = 0 ∧
        ν Set.univ ≤ ENNReal.ofReal (g a) ∧ MeasureTheory.Integrable (fun t : ℝ => t) ν ∧
        ∫ t, t ∂ν ≤ g z ∧
        ∀ x : ℝ, 0 ≤ x → g (z + x • a) =
          g z + derivWithin (fun y : ℝ => g (z + y • a)) (Set.Ici 0) 0 * x + ∫ t, max (x - t) 0 ∂ν) ∧
    ∀ (n q : ℕ) (a : Fin n → Fin d → ℝ) (μ : Fin n → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ μ j) →
      dirRank a ≤ q → ∑ j, μ j * g (a j) ≤ q * g (∑ j, μ j • a j) := by
  refine ⟨?_,rank_bound g hg⟩
  intro z a hz ha
  let f := fun x : ℝ => g (z + x • a)
  let D := fun x : ℝ => derivWithin f (Set.Ici x) x
  obtain ⟨e0,h0,hc,hm,hr,hlo,hft⟩ := Curv.data g hg z a hz ha
  have rep := Curv.represent f D (g a) h0 hc hm hr hlo hft
  change f 0 = g z at e0
  rw [e0] at rep
  exact rep
