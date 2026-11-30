-- Prove2me | solution 1 for ProdMomentConc.lemma_A_2_ii_eps_L
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:45:20.15948+00:00
-- url     : https://prove2.me/submissions/2564af8b-7476-4ce1-94fb-bc1e12559117

import Mathlib
import Definitions.hex_93.hex_a5.Def_OAIQWLLH000
import Definitions.hex_03.hex_8b.Def_ProdMomentConc_edgeCount
import Definitions.hex_32.hex_1b.Def_ProdMomentConc_auxGraph
import Definitions.hex_81.hex_ce.Def_ProdMomentConc_kSubsetLaw
import Definitions.hex_8a.hex_db.Def_ProdMomentConc_Lk


open MeasureTheory ProbabilityTheory

section -- TailAlgebra


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem poisson_parameter {a b K : ℝ} (hb : 0 < b) (hba : b < a) (haK : a ≤ K) :
    ∃ x : ℝ, 0 ≤ x ∧ b * (Real.exp x - 1) - x*a ≤ -((a-b)^2/(2*K)) := by
  have ha : 0 < a := hb.trans hba
  have hsum : 0 < a+b := by positivity
  have hK : 0 < K := ha.trans_le haK
  let x := 2*(a-b)/(a+b)
  have hxn : 0 ≤ x := div_nonneg (by linarith) hsum.le
  have hxt : x < 2 := (div_lt_iff₀ hsum).2 (by linarith)
  have ration : (2+x)/(2-x) = a/b := by
    have h : 2-x ≠ 0 := by linarith
    apply (div_eq_div_iff h hb.ne').2
    dsimp [x]
    field_simp
    <;> ring
  refine ⟨x,hxn,?_⟩
  calc
    _ ≤ b*(a/b-1)-x*a := by
      have h := Real.exp_le_two_add_div_two_sub hxn hxt
      rw [ration] at h
      linarith [mul_le_mul_of_nonneg_left h hb.le]
    _ = -((a-b)^2/(a+b)) := by
      dsimp [x]
      field_simp
      <;> ring
    _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hsum (by linarith))

theorem poisson_scaled {r mean K D : ℝ} (hmean : 0 < mean) (hr : mean < r)
    (hD : 0 < D) (hrK : r ≤ K*D) :
    ∃ t : ℝ, 0 ≤ t ∧ mean/D*(Real.exp (t*D)-1)-t*r ≤
      -((r-mean)^2/(2*K*D^2)) := by
  obtain ⟨x,hx,h⟩ := poisson_parameter (div_pos hmean hD)
    (div_lt_div_of_pos_right hr hD) ((div_le_iff₀ hD).2 hrK)
  refine ⟨x/D, div_nonneg hx hD.le,?_⟩
  rw [div_mul_cancel₀ x hD.ne',show x/D*r=x*(r/D) by ring]
  have eq : ((r/D-mean/D)^2/(2*K)) = (r-mean)^2/(2*K*D^2) := by
    have hK : 0 < K := by
      apply pos_of_mul_pos_left (hmean.trans (hr.trans_le hrK)) hD.le
    field_simp
    <;> ring
  rwa [eq] at h

theorem analytic_bernoulli (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : ℝ) :
    1+p*(Real.exp x-1) ≤ Real.exp (x*p+x^2/8) := by
  let q : Set.Icc (0:ℝ) 1 := ⟨p,p0,p1⟩
  let ν := bernoulliMeasure (1:ℝ) 0 q
  have b : ∀ᵐ w ∂ν, w ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by norm_num) (by norm_num)
  have mean : (∫ w : ℝ, w ∂ν) = p := by
    simp [ν,q,integral_bernoulliMeasure]
  have hh := (hasSubgaussianMGF_of_mem_Icc (μ:=ν) (X:=fun w : ℝ => w)
    measurable_id.aemeasurable b).mgf_le x
  change (∫ w : ℝ, Real.exp (x*(w-(∫ z : ℝ, z ∂ν))) ∂ν) ≤ _ at hh
  rw [mean] at hh
  have hmain : p*Real.exp (x*(1-p))+(1-p)*Real.exp (x*(0-p)) ≤ Real.exp (x^2/8) := by
    change (∫ w : ℝ, Real.exp (x*(w-p)) ∂(bernoulliMeasure (1:ℝ) 0 q)) ≤ _ at hh
    rw [integral_bernoulliMeasure] at hh
    convert hh using 1 <;> simp [q, NNReal.smul_def, smul_eq_mul] <;> ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-x*p))
  rw [← Real.exp_add]
  have e1 : Real.exp (x*(1-p)) = Real.exp (-x*p)*Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e0 : Real.exp (x*(0-p)) = Real.exp (-x*p) := by congr 1; ring
  have er : -x*p+(x*p+x^2/8)=x^2/8 := by ring
  rw [er]
  rw [e1,e0] at hmain
  calc
    _ = p*(Real.exp (-x*p)*Real.exp x)+(1-p)*Real.exp (-x*p) := by ring
    _ ≤ _ := hmain

theorem subset_law_probability (n k : ℕ) (kn : k ≤ n) :
    IsProbabilityMeasure (kSubsetLaw n k) := by
  classical
  unfold kSubsetLaw
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have eq : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  rw [eq]
  apply isProbabilityMeasure_uniformOn A.finite_toSet
  apply Finset.card_pos.mp
  simpa [A,Finset.card_powersetCard] using Nat.choose_pos kn

theorem neighborhood_degree_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) (S : Finset (Fin n)) :
    Lk P S ≤ ∑ i ∈ S, (P i).card := by
  classical
  unfold Lk
  exact Finset.card_biUnion_le

theorem neighborhood_event_zero {m n k r D : ℕ} (P : Fin n → Finset (Fin m))
    (hD : ∀ i, (P i).card ≤ D) (hr : k*D ≤ r) :
    (kSubsetLaw n k).real {S | r < Lk P S} = 0 := by
  classical
  let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let event : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => r < Lk P S)
  have law : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,Finset.mem_powersetCard]
  have event_eq : {S : Finset (Fin n) | r < Lk P S} = (event : Set (Finset (Fin n))) := by
    ext S
    simp [event]
  have empty : A ∩ event = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hA,hevent⟩ := Finset.mem_inter.mp hs
    have hsize := (Finset.mem_powersetCard.mp hA).2
    have he := (Finset.mem_filter.mp hevent).2
    have width : (∑ i ∈ S,(P i).card) ≤ k*D := by
      calc
        _ ≤ ∑ _i ∈ S,D := Finset.sum_le_sum (fun i _ => hD i)
        _ = _ := by simp [hsize,Nat.mul_comm]
    exact (not_lt_of_ge (((neighborhood_degree_sum P S).trans width).trans hr)) he
  rw [kSubsetLaw,law,event_eq,Measure.real,uniformOn_apply_finset,empty]
  simp

end ProdMomentConc.Regular

end

section -- FractionalGraphPrep


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

def dependencyNeighbors {m n : ℕ} (P : Fin n → Finset (Fin m)) (j : Fin m) :
    Finset (Fin n) := Finset.univ.filter (fun i => j ∈ P i)

noncomputable def neighborHit {m n : ℕ} (P : Fin n → Finset (Fin m))
    (j : Fin m) (S : Finset (Fin n)) : ℝ := by
  classical
  exact if ∃ i ∈ dependencyNeighbors P j, i ∈ S then 1 else 0

noncomputable def neighborCenter {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ)
    (j : Fin m) : ℝ := min 1 (((k:ℝ)/n)*(dependencyNeighbors P j).card)

theorem neighborhood_stable_disjoint {m n : ℕ} (P : Fin n → Finset (Fin m))
    {J : Finset (Fin m)} (stable : Fractional.Stable (auxGraph P) J) :
    ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (dependencyNeighbors P j) (dependencyNeighbors P l) := by
  classical
  intro j hj l hl different
  apply Finset.disjoint_left.mpr
  intro i hij hil
  exact stable j hj l hl
    ⟨different, i, (Finset.mem_filter.mp hij).2, (Finset.mem_filter.mp hil).2⟩

theorem sum_hits_eq_neighborhood {m n : ℕ} (P : Fin n → Finset (Fin m))
    (S : Finset (Fin n)) : (∑ j, neighborHit P j S) = (Lk P S:ℝ) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (fun j => ∃ i ∈ dependencyNeighbors P j, i ∈ S)
  have hF : F = S.biUnion P := by
    ext j
    simp only [F,dependencyNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,his⟩
      exact ⟨i,his,hi⟩
    · rintro ⟨i,his,hi⟩
      exact ⟨i,hi,his⟩
  have hx : (∑ j, neighborHit P j S) = ∑ _j ∈ F, (1:ℝ) := by
    rw [show F = Finset.univ.filter _ from rfl, Finset.sum_filter]
    rfl
  rw [hx,hF,Lk]
  simp

private theorem incident_card_sum {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    (∑ j, (dependencyNeighbors P j).card) = edgeCount P := by
  classical
  have total (i : Fin n) : (∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0) = (P i).card := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ j : Fin m, ∑ i : Fin n, if j ∈ P i then (1 : ℕ) else 0 := by
      simp only [dependencyNeighbors,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if j ∈ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [total,edgeCount]

theorem sum_clipped_centers_le {m n : ℕ} (P : Fin n → Finset (Fin m)) (k : ℕ) :
    (∑ j, neighborCenter P k j) ≤ dR P*(k:ℝ) := by
  calc
    _ ≤ ∑ j, ((k:ℝ)/n)*((dependencyNeighbors P j).card:ℝ) :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = ((k:ℝ)/n)*((edgeCount P:ℕ):ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, incident_card_sum]
    _ = _ := by unfold dR; ring

end ProdMomentConc.Regular

end

section -- FractionalMoment


open scoped BigOperators
open MeasureTheory
open OAI.LinearListHadwiger

namespace ProdMomentConc

private theorem fractionalCover_cost_one_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {w : Finset V → ℝ} (hw : Fractional.Cover G w) :
    1 ≤ Fractional.cost w := by
  let x : V := Classical.choice inferInstance
  apply (hw.2.2 x).trans
  apply Finset.sum_le_sum
  intro C _
  split <;> simp [hw.1]

private theorem fractionalCover_singletons {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fractional.Cover G Fractional.singletonWeights := by
  classical
  have hw (C : Finset V) : 0 ≤ Fractional.singletonWeights C := by
    unfold Fractional.singletonWeights
    apply Finset.sum_nonneg
    intro x _
    split <;> norm_num
  refine ⟨hw, ?_, ?_⟩
  · intro C hC
    unfold Fractional.singletonWeights
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    intro h
    exact hC (h ▸ Fractional.stable_singleton G x)
  · intro x
    have hs : Fractional.singletonWeights ({x} : Finset V) = 1 := by
      simp [Fractional.singletonWeights, Finset.singleton_inj]
    calc
      1 = (if x ∈ ({x} : Finset V) then Fractional.singletonWeights {x} else 0) := by simp [hs]
      _ ≤ ∑ C : Finset V, if x ∈ C then Fractional.singletonWeights C else 0 := by
        apply Finset.single_le_sum (f := fun C : Finset V =>
          if x ∈ C then Fractional.singletonWeights C else 0) _ (Finset.mem_univ {x})
        intro C _
        split <;> simp [hw]

private theorem tail_of_cover {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) (w : Finset V → ℝ) (hw : Fractional.Cover G w) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.cost w * (Fintype.card V : ℝ)))) := by
  classical
  let W := Fractional.cost w
  let M : ℝ := Fintype.card V
  let Q := W * M
  have hW : 0 < W := zero_lt_one.trans_le (fractionalCover_cost_one_le hw)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : 0 < Q := mul_pos hW hM
  let tilt := 4 * t / Q
  have htilt : 0 < tilt := div_pos (mul_pos (by norm_num) ht) hQ
  let D := tilt^2 * Q / 8
  let d (x : V) := ∑ C : Finset V, if x ∈ C then w C else 0
  have hd (x : V) : 1 ≤ d x := hw.2.2 x
  have hdpos (x : V) : 0 < d x := zero_lt_one.trans_le (hd x)
  let p (C : Finset V) := w C / W
  have hp (C : Finset V) : 0 ≤ p C := div_nonneg (hw.1 C) hW.le
  have hpSum : ∑ C, p C = 1 := by
    rw [show (∑ C, p C) = W / W by simp [p, ← Finset.sum_div, W, Fractional.cost],
      div_self hW.ne']
  let q (x : V) := tilt * W / d x
  have hq (x : V) : 0 ≤ q x := div_nonneg (mul_nonneg htilt.le hW.le) (hdpos x).le
  have hdq (x : V) : d x * q x = tilt * W := by
    rw [mul_comm, div_mul_cancel₀ _ (hdpos x).ne']
  let X (ω : Ω) := ∑ x, (Z x ω - a x)
  let A (C : Finset V) (ω : Ω) := ∑ x ∈ C, q x * (Z x ω - a x)
  let B (C : Finset V) := ∑ x ∈ C, (q x)^2
  let F (C : Finset V) (ω : Ω) := A C ω - B C / 8
  have hswap (u : V → ℝ) :
      (∑ C : Finset V, p C * ∑ x ∈ C, u x) = (∑ x, d x * u x) / W := by
    simp only [p, div_mul_eq_mul_div₀, ← Finset.sum_div]
    congr 1
    calc
      _ = ∑ C : Finset V, ∑ x : V, if x ∈ C then w C * u x else 0 := by
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp only [d, Finset.sum_mul, ite_mul, zero_mul]
  have hA (ω : Ω) : (∑ C, p C * A C ω) = tilt * X ω := by
    rw [hswap]
    simp only [← mul_assoc, hdq, ← Finset.mul_sum]
    change tilt * W * X ω / W = tilt * X ω
    rw [show tilt * W * X ω = (tilt * X ω) * W by ring, mul_div_cancel_right₀ _ hW.ne']
  have hB : (∑ C, p C * B C) ≤ tilt^2 * Q := by
    rw [hswap, div_le_iff₀ hW]
    calc
      _ ≤ ∑ _x : V, (tilt * W)^2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [pow_two, ← mul_assoc, hdq, pow_two]
        exact mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg htilt.le hW.le) (hd x))
          (mul_nonneg htilt.le hW.le)
      _ = _ := by simp [nsmul_eq_mul, Q, M]; ring
  have hJensen (ω : Ω) :
      Real.exp (tilt * X ω - D) ≤ ∑ C, p C * Real.exp (F C ω) := by
    have hle : tilt * X ω - D ≤ ∑ C, p C * F C ω := by
      simp only [F, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, hA]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hB (by norm_num)) _
    refine (Real.exp_le_exp.mpr hle).trans ?_
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (w := p) (p := fun C => F C ω) (fun C _ => hp C) hpSum
      (fun _ _ => Set.mem_univ _)
  have hnorm (C : Finset V) (hC : Fractional.Stable G C) :
      (∫ ω, Real.exp (F C ω) ∂μ) ≤ 1 := by
    calc
      _ = Real.exp (-(B C / 8)) * ∫ ω, Real.exp (A C ω) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun ω => ?_
        change Real.exp (F C ω) = Real.exp (-(B C / 8)) * Real.exp (A C ω)
        rw [← Real.exp_add]
        simp [F, sub_eq_add_neg, add_comm]
      _ ≤ Real.exp (-(B C / 8)) * Real.exp (B C / 8) :=
        mul_le_mul_of_nonneg_left (hClass C hC q hq) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hI : (∫ ω, Real.exp (tilt * X ω - D) ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ ω, ∑ C, p C * Real.exp (F C ω) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hJensen
      _ = ∑ C, p C * ∫ ω, Real.exp (F C ω) ∂μ := by
        rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
        simp only [integral_const_mul]
      _ ≤ ∑ C, p C := by
        apply Finset.sum_le_sum
        intro C _
        by_cases hC : Fractional.Stable G C
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm C hC) (hp C)
        · simp [p, hw.2.1 C hC]
      _ = 1 := hpSum
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hevent : event = {ω | Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)} := by
    ext ω
    change (∑ x, a x) + t ≤ (∑ x, Z x ω) ↔
      Real.exp (tilt * t - D) ≤ Real.exp (tilt * X ω - D)
    rw [Real.exp_le_exp, sub_le_sub_iff_right, mul_le_mul_iff_right₀ htilt]
    dsimp only [X]
    rw [Finset.sum_sub_distrib, le_sub_iff_add_le, add_comm t]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => Real.exp (tilt * X ω - D))
    (ae_of_all _ fun _ => (Real.exp_pos _).le) Integrable.of_finite (Real.exp (tilt * t - D))
  rw [← hevent] at hMarkov
  change μ.real event ≤ Real.exp (-(2 * t^2 / Q))
  calc
    _ ≤ 1 / Real.exp (tilt * t - D) := (le_div_iff₀ (Real.exp_pos _)).mpr (by
      simpa only [mul_comm] using hMarkov.trans hI)
    _ = Real.exp (-(2 * t^2 / Q)) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp [D, tilt]
      field_simp [hQ.ne']
      ring

/-- A fractional stable cover turns one-sided class moment bounds into a global tail estimate. -/
theorem fractionalMoment_tail {Ω : Type*} {V : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (Z : V → Ω → ℝ) (a : V → ℝ)
    (hClass : ∀ C : Finset V, Fractional.Stable G C → ∀ q : V → ℝ, (∀ x, 0 ≤ q x) →
      (∫ ω, Real.exp (∑ x ∈ C, q x * (Z x ω - a x)) ∂μ) ≤
        Real.exp ((∑ x ∈ C, (q x)^2) / 8))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω} ≤
      Real.exp (-(2 * t^2 / (Fractional.number G * (Fintype.card V : ℝ)))) := by
  let costs : Set ℝ := {c | ∃ w, Fractional.Cover G w ∧ Fractional.cost w = c}
  have hne : costs.Nonempty :=
    ⟨_, Fractional.singletonWeights, fractionalCover_singletons G, rfl⟩
  have hlower : ∀ c ∈ costs, 1 ≤ c := by
    rintro c ⟨w, hw, rfl⟩
    exact fractionalCover_cost_one_le hw
  have hχ : 1 ≤ Fractional.number G := le_csInf hne hlower
  have hdenom : Fractional.number G * (Fintype.card V : ℝ) ≠ 0 :=
    (mul_pos (zero_lt_one.trans_le hχ) (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  let f (c : ℝ) := Real.exp (-(2 * t^2 / (c * (Fintype.card V : ℝ))))
  let event : Set Ω := {ω | (∑ x, a x) + t ≤ ∑ x, Z x ω}
  have hclosed : f '' costs ⊆ Set.Ici (μ.real event) := by
    rintro _ ⟨c, ⟨w, hw, rfl⟩, rfl⟩
    exact tail_of_cover μ G Z a hClass t ht w hw
  have hcont : ContinuousAt f (Fractional.number G) :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div (continuousAt_id.mul continuousAt_const) hdenom).neg)
  exact closure_minimal hclosed isClosed_Ici (mem_closure_image hcont
    (csInf_mem_closure hne ⟨1, hlower⟩))

#print axioms fractionalMoment_tail
end ProdMomentConc

end

section -- SubsetInclusion


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem desc_factorial_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    (k.descFactorial a : ℝ) / (n.descFactorial a : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have kv : a < k := by omega
    have nv : a < n := kv.trans_le kn
    have np : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have dp : (0 : ℝ) < ((n-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-a by omega)
    have shrink : ((k-a : ℕ) : ℝ)/((n-a : ℕ) : ℝ) ≤ (k : ℝ)/(n : ℝ) := by
      apply (div_le_div_iff₀ dp np).2
      rw [Nat.cast_sub kv.le,Nat.cast_sub nv.le]
      have h : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast kn
      nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (a : ℝ) by positivity)]
    simp only [Nat.descFactorial_succ,Nat.cast_mul]
    rw [mul_div_mul_comm,pow_succ']
    exact mul_le_mul shrink (ih (by omega)) (by positivity) (by positivity)

theorem choose_remainder_ratio_le_pow (n k a : ℕ) (ak : a ≤ k) (kn : k ≤ n) :
    ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ)/(n : ℝ))^a := by
  have na : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (ak.trans kn)).ne'
  have nk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos kn).ne'
  have fac : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have divs : ((n-a).choose (k-a) : ℝ) / (n.choose k : ℝ) =
      (k.choose a : ℝ) / (n.choose a : ℝ) := by
    apply (div_eq_div_iff nk na).2
    exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.choose_mul (n := n) ak).symm.trans (Nat.mul_comm _ _))
  rw [divs]
  have h := desc_factorial_ratio_le_pow n k a ak kn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ fac] at h
  exact h

/-- Containing a prescribed t-subset under uniform sampling is no likelier
than the product of the t marginal inclusion probabilities. -/
theorem subset_inclusion_probability_le (n k : ℕ) (kn : k ≤ n) (T : Finset (Fin n)) :
    (kSubsetLaw n k).real {S | T ⊆ S} ≤ ((k : ℝ)/(n : ℝ))^T.card := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  let A := U.powersetCard k
  let E := Finset.univ.filter fun S : Finset (Fin n) => T ⊆ S
  have coeA : {S : Finset (Fin n) | S.card = k} = (A : Set (Finset (Fin n))) := by
    ext S
    simp [A,U,Finset.mem_powersetCard]
  have coeE : {S : Finset (Fin n) | T ⊆ S} = (E : Set (Finset (Fin n))) := by
    ext S
    simp [E]
  have inter : A ∩ E = A.filter (T ⊆ ·) := by
    ext S
    simp [E]
  rw [kSubsetLaw,coeA,coeE,Measure.real,uniformOn_apply_finset,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,inter]
  by_cases ct : T.card ≤ k
  · have eq := Finset.card_filter_powersetCard_subset T U k (Finset.subset_univ T) ct
    change (↑(A.filter (T ⊆ ·)).card : ℝ) / (A.card : ℝ) ≤ _
    rw [eq]
    simpa only [A,U,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      using choose_remainder_ratio_le_pow n k T.card ct kn
  · have none : A.filter (T ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨inA,sub⟩ := Finset.mem_filter.mp hS
      have size := (Finset.mem_powersetCard.mp inA).2
      exact ct (size ▸ Finset.card_le_card sub)
    rw [none]
    simpa only [Finset.card_empty,Nat.cast_zero,zero_div] using
      (show (0 : ℝ) ≤ ((k : ℝ)/(n : ℝ))^T.card by positivity)

end ProdMomentConc.Regular

end

section -- JointHits


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProdMomentConc.Regular

theorem kSubsetLaw_isProbabilityMeasure (n k : ℕ) (kn : k ≤ n) :
    IsProbabilityMeasure (kSubsetLaw n k) := by
  classical
  unfold kSubsetLaw
  apply isProbabilityMeasure_uniformOn (Set.toFinite _)
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using kn)
  exact ⟨S, (Finset.mem_powersetCard.mp hS).2⟩

/-- For disjoint neighborhoods, every joint hit supplies a tuple of distinct
witnesses in the sample. Sum the fixed-set inclusion bound over these tuples. -/
theorem joint_hit_probability_le_raw (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l)) :
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
      ∏ j ∈ J, ((k : ℝ) / (n : ℝ)) * (N j).card := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let Witness := (j : J) → N j.val
  have distinct (f : Witness) : Function.Injective (fun j : J => (f j).val) := by
    intro j l eq
    change (f j).val = (f l).val at eq
    by_contra hne
    have hne' : j.val ≠ l.val := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj j.val j.property l.val l.property hne')
      (f j).property (by rw [eq]; exact (f l).property)
  let T (f : Witness) : Finset (Fin n) :=
    Finset.univ.map ⟨fun j : J => (f j).val, distinct f⟩
  have cards (f : Witness) : (T f).card = J.card := by
    simp only [T, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  let E (f : Witness) : Set (Finset (Fin n)) := {S | T f ⊆ S}
  have cover : {S : Finset (Fin n) | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ⊆ ⋃ f, E f := by
    intro S hS
    have h' (j : J) : ∃ i ∈ N j.val, i ∈ S := hS j.val j.property
    choose w hwN hwS using h'
    let f : Witness := fun j => ⟨w j, hwN j⟩
    apply Set.mem_iUnion.mpr
    refine ⟨f, ?_⟩
    change T f ⊆ S
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hwS j
  calc
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
        (kSubsetLaw n k).real (⋃ f, E f) := measureReal_mono cover
    _ ≤ ∑ f, (kSubsetLaw n k).real (E f) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Witness, ((k : ℝ) / (n : ℝ)) ^ J.card := by
      apply Finset.sum_le_sum
      intro f _
      change (kSubsetLaw n k).real {S | T f ⊆ S} ≤ _
      rw [← cards f]
      exact subset_inclusion_probability_le n k kn (T f)
    _ = (∏ j ∈ J, ((N j).card : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ J.card := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      change (Fintype.card ((j : J) → N j.val) : ℝ) * _ = _
      simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
      rw [Finset.prod_coe_sort J (fun j => ((N j).card : ℝ))]
    _ = ∏ j ∈ J, ((k : ℝ) / (n : ℝ)) * (N j).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- Saturated marginal bounds contribute a factor of one, so their hit
conditions can be dropped before the witness count. -/
theorem joint_hit_probability_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l)) :
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
      ∏ j ∈ J, min 1 (((k : ℝ) / (n : ℝ)) * (N j).card) := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let q (j : ι) : ℝ := ((k : ℝ) / (n : ℝ)) * (N j).card
  let J' := J.filter (fun j => q j < 1)
  have sub : J' ⊆ J := Finset.filter_subset _ _
  have cap : (∏ j ∈ J', q j) = ∏ j ∈ J, min 1 (q j) := by
    calc
      (∏ j ∈ J', q j) = ∏ j ∈ J', min 1 (q j) := by
        apply Finset.prod_congr rfl
        intro j hj
        exact (min_eq_right (Finset.mem_filter.mp hj).2.le).symm
      _ = _ := by
        apply Finset.prod_subset sub
        intro j hj hnot
        exact min_eq_left (le_of_not_gt fun hlt => hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩))
  calc
    (kSubsetLaw n k).real {S | ∀ j ∈ J, ∃ i ∈ N j, i ∈ S} ≤
        (kSubsetLaw n k).real {S | ∀ j ∈ J', ∃ i ∈ N j, i ∈ S} := by
      exact measureReal_mono (by
        intro S hS j hj
        exact hS j (sub hj)) (measure_ne_top _ _)
    _ ≤ ∏ j ∈ J', q j :=
      joint_hit_probability_le_raw n k kn J' N
        (fun j hj l hl hne => hdisj j (sub hj) l (sub hl) hne)
    _ = _ := cap

#print axioms joint_hit_probability_le

end ProdMomentConc.Regular

end

section -- ClassMoment


open MeasureTheory
open scoped BigOperators

namespace ProdMomentConc.Regular

private def hit {ι : Type*} {n : ℕ}
    (N : ι → Finset (Fin n)) (j : ι) (S : Finset (Fin n)) : ℝ :=
  if ∃ i ∈ N j, i ∈ S then 1 else 0

/-- Expand the class moment over subsets of hit vertices. Disjointness bounds
each joint hit by the corresponding product of capped marginal bounds. -/
private theorem uncentered_class_moment_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l))
    (t : ι → ℝ) (ht : ∀ j ∈ J, 0 ≤ t j) :
    (∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k)) ≤
      ∏ j ∈ J, (1 + min 1 (((k : ℝ) / (n : ℝ)) * (N j).card) * (Real.exp (t j) - 1)) := by
  classical
  have := kSubsetLaw_isProbabilityMeasure n k kn
  let a (j : ι) : ℝ := min 1 (((k : ℝ) / (n : ℝ)) * (N j).card)
  let g (j : ι) : ℝ := Real.exp (t j) - 1
  let A (T : Finset ι) : Set (Finset (Fin n)) := {S | ∀ j ∈ T, ∃ i ∈ N j, i ∈ S}
  let c (T : Finset ι) : ℝ := ∏ j ∈ T, g j
  let F (T : Finset ι) : Finset (Fin n) → ℝ :=
    (A T).indicator fun _ => c T
  have expand (S : Finset (Fin n)) :
      Real.exp (∑ j ∈ J, t j * hit N j S) = ∑ T ∈ J.powerset, F T S := by
    calc
      _ = ∏ j ∈ J, (1 + if ∃ i ∈ N j, i ∈ S then g j else 0) := by
        rw [Real.exp_sum]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : ∃ i ∈ N j, i ∈ S
        · simp [hit, g, hj]
        · simp [hit, hj]
      _ = ∑ T ∈ J.powerset, ∏ j ∈ T, if ∃ i ∈ N j, i ∈ S then g j else 0 :=
        Finset.prod_one_add _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hA : S ∈ A T
        · rw [show F T S = c T from Set.indicator_of_mem hA _]
          apply Finset.prod_congr rfl
          intro j hj
          exact if_pos (hA j hj)
        · rw [show F T S = 0 from Set.indicator_of_notMem hA _]
          have misses : ∃ j ∈ T, ¬ (∃ i ∈ N j, i ∈ S) := by
            by_contra! all
            exact hA all
          obtain ⟨j, hj, miss⟩ := misses
          exact Finset.prod_eq_zero hj (if_neg miss)
  calc
    (∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k)) =
        ∫ S, ∑ T ∈ J.powerset, F T S ∂(kSubsetLaw n k) :=
      integral_congr_ae (Filter.Eventually.of_forall expand)
    _ = ∑ T ∈ J.powerset, ∫ S, F T S ∂(kSubsetLaw n k) :=
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ ≤ ∑ T ∈ J.powerset, (∏ j ∈ T, a j) * c T := by
      apply Finset.sum_le_sum
      intro T hT
      have sub := Finset.mem_powerset.mp hT
      change (∫ S, (A T).indicator (fun _ => c T) S ∂(kSubsetLaw n k)) ≤ _
      rw [integral_indicator_const (c T) ((Set.toFinite (A T)).measurableSet), smul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact joint_hit_probability_le n k kn T N
          (fun j hj l hl hne => hdisj j (sub hj) l (sub hl) hne)
      · exact Finset.prod_nonneg fun j hj =>
          sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht j (sub hj)))
    _ = ∏ j ∈ J, (1 + a j * g j) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib]

/-- Center a stable class at the capped marginal bounds. The scalar
Bernoulli inequality supplies the bound on each factor. -/
theorem centered_class_moment_le (n k : ℕ) (kn : k ≤ n)
    {ι : Type*} (J : Finset ι) (N : ι → Finset (Fin n))
    (hdisj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (N j) (N l))
    (t : ι → ℝ) (ht : ∀ j ∈ J, 0 ≤ t j)
    (hBer : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ x : ℝ,
      1 + p * (Real.exp x - 1) ≤ Real.exp (x * p + x ^ 2 / 8)) :
    (∫ S, Real.exp (∑ j ∈ J, t j *
        ((if ∃ i ∈ N j, i ∈ S then (1 : ℝ) else 0) -
          min 1 (((k : ℝ) / (n : ℝ)) * (N j).card))) ∂(kSubsetLaw n k)) ≤
      Real.exp ((∑ j ∈ J, (t j) ^ 2) / 8) := by
  let a (j : ι) : ℝ := min 1 (((k : ℝ) / (n : ℝ)) * (N j).card)
  let center : ℝ := ∑ j ∈ J, t j * a j
  change (∫ S, Real.exp (∑ j ∈ J, t j * (hit N j S - a j)) ∂(kSubsetLaw n k)) ≤ _
  have hsplit (S : Finset (Fin n)) :
      (∑ j ∈ J, t j * (hit N j S - a j)) =
        -center + (∑ j ∈ J, t j * hit N j S) := by
    dsimp [center]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have ha₀ (j : ι) : 0 ≤ a j := by
    dsimp [a]
    exact le_min (by norm_num) (by positivity)
  have ha₁ (j : ι) : a j ≤ 1 := min_le_left _ _
  calc
    (∫ S, Real.exp (∑ j ∈ J, t j * (hit N j S - a j)) ∂(kSubsetLaw n k)) =
        Real.exp (-center) * ∫ S, Real.exp (∑ j ∈ J, t j * hit N j S) ∂(kSubsetLaw n k) := by
      simp_rw [hsplit, Real.exp_add]
      rw [integral_const_mul]
    _ ≤ Real.exp (-center) * ∏ j ∈ J, (1 + a j * (Real.exp (t j) - 1)) :=
      mul_le_mul_of_nonneg_left (uncentered_class_moment_le n k kn J N hdisj t ht)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-center) * ∏ j ∈ J, Real.exp (t j * a j + (t j) ^ 2 / 8) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.prod_le_prod
      · intro j hj
        have hg := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht j hj))
        exact add_nonneg zero_le_one (mul_nonneg (ha₀ j) hg)
      · exact fun j _ => hBer (a j) (ha₀ j) (ha₁ j) (t j)
    _ = Real.exp ((∑ j ∈ J, (t j) ^ 2) / 8) := by
      rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib, ← Finset.sum_div]
      dsimp [center]
      congr 1
      ring

#print axioms centered_class_moment_le

end ProdMomentConc.Regular

end

section -- DegreeMoment


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

/-- Expansion over included subsets compares the exponential moment of a
nonnegative weighted sample without replacement to independent inclusions. -/
theorem degree_moment_le_prod {n k : ℕ} (hkn : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ S, Real.exp (t * ∑ i ∈ S, w i) ∂(kSubsetLaw n k)) ≤
      ∏ i, (1 + ((k : ℝ) / n) * (Real.exp (t * w i) - 1)) := by
  classical
  let ν := kSubsetLaw n k
  let : IsFiniteMeasure ν := by
    change IsFiniteMeasure (uniformOn {S : Finset (Fin n) | S.card = k})
    infer_instance
  let U := (Finset.univ : Finset (Fin n))
  let p : ℝ := (k : ℝ) / n
  let g (i : Fin n) := Real.exp (t * w i) - 1
  let A (T : Finset (Fin n)) : Set (Finset (Fin n)) := {S | T ⊆ S}
  let c (T : Finset (Fin n)) : ℝ := ∏ i ∈ T, g i
  let F (T : Finset (Fin n)) : Finset (Fin n) → ℝ :=
    (A T).indicator (fun _ => c T)
  have hg (i : Fin n) : 0 ≤ g i :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (hw i)))
  have expand (S : Finset (Fin n)) :
      Real.exp (t * ∑ i ∈ S, w i) = ∑ T ∈ U.powerset, F T S := by
    calc
      _ = ∏ i ∈ S, (1 + g i) := by
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro i _
        dsimp only [g]
        ring
      _ = ∑ T ∈ S.powerset, c T := Finset.prod_one_add S
      _ = ∑ T ∈ S.powerset, F T S := by
        apply Finset.sum_congr rfl
        intro T hT
        have hST : S ∈ A T := Finset.mem_powerset.mp hT
        change c T = (A T).indicator (fun _ => c T) S
        rw [Set.indicator_of_mem hST]
      _ = ∑ T ∈ U.powerset, F T S := by
        apply Finset.sum_subset
        · intro T _
          exact Finset.mem_powerset.mpr (Finset.subset_univ T)
        · intro T _ hT
          exact Set.indicator_of_notMem
            (fun h : S ∈ A T => hT (Finset.mem_powerset.mpr h)) _
  calc
    _ = ∫ S, ∑ T ∈ U.powerset, F T S ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall expand)
    _ = ∑ T ∈ U.powerset, ∫ S, F T S ∂ν :=
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)
    _ ≤ ∑ T ∈ U.powerset, p ^ T.card * c T := by
      apply Finset.sum_le_sum
      intro T _
      change (∫ S, (A T).indicator (fun _ => c T) S ∂ν) ≤ _
      rw [integral_indicator_const (c T) ((Set.toFinite (A T)).measurableSet), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (subset_inclusion_probability_le n k hkn T)
        (Finset.prod_nonneg fun i _ => hg i)
    _ = ∏ i, (1 + p * g i) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Bounding each score by a common cap gives a Poisson exponential moment
bound for the degree sum. -/
theorem degree_moment_le_exp {n k : ℕ} (hkn : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : ℝ) (hD : 0 < D) (hcap : ∀ i, w i ≤ D)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ S, Real.exp (t * ∑ i ∈ S, w i) ∂(kSubsetLaw n k)) ≤
      Real.exp ((((k : ℝ) / n) * (∑ i, w i) / D) * (Real.exp (t * D) - 1)) := by
  let p : ℝ := (k : ℝ) / n
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hg (i : Fin n) : 0 ≤ Real.exp (t * w i) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (hw i)))
  have chord (i : Fin n) : Real.exp (t * w i) - 1 ≤
      (w i / D) * (Real.exp (t * D) - 1) := by
    have hz : 0 ≤ w i / D := div_nonneg (hw i) hD.le
    have hzo : w i / D ≤ 1 := (div_le_one hD).mpr (hcap i)
    have hsum : (1 - w i / D) + w i / D = 1 := by ring
    have expConv : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
    obtain ⟨_, hconv⟩ := expConv
    have h := hconv (x := 0) (y := t * D) (a := 1 - w i / D) (b := w i / D)
      (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hzo) hz hsum
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have harg : (w i / D) * (t * D) = t * w i := by
      field_simp
    rw [harg] at h
    linarith
  calc
    _ ≤ ∏ i, (1 + p * (Real.exp (t * w i) - 1)) :=
      degree_moment_le_prod hkn w hw t ht
    _ ≤ Real.exp (∑ i, p * (Real.exp (t * w i) - 1)) :=
      Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg hp (hg i))
    _ ≤ Real.exp (∑ i, p * ((w i / D) * (Real.exp (t * D) - 1))) := by
      apply Real.exp_le_exp.mpr
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord i) hp
    _ = _ := by
      congr 1
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      dsimp only [p]
      ring

end ProdMomentConc.Regular

#print axioms ProdMomentConc.Regular.degree_moment_le_prod
#print axioms ProdMomentConc.Regular.degree_moment_le_exp

end

section -- DegreeTail


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

theorem neighborhood_degree_tail {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i,(P i).card ≤ ΔR) (hused : ∀ j,∃ i,j ∈ P i)
    (r k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hrk : dR P*(k:ℝ) < (r:ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r:ℝ)-dR P*(k:ℝ))^2*(1/(2*(k:ℝ)*(ΔR:ℝ)^2)))) := by
  classical
  by_cases hlarge : k*ΔR ≤ r
  · rw [neighborhood_event_zero P hΔR hlarge]
    exact Real.exp_nonneg _
  by_cases hempty : m = 0
  · subst m
    have zero (i : Fin n) : (P i).card ≤ 0 := by
      rw [Finset.eq_empty_of_isEmpty (P i)]
      simp
    rw [neighborhood_event_zero P zero (by simp)]
    exact Real.exp_nonneg _
  let X : Finset (Fin n) → ℝ := fun S => ∑ i ∈ S, ((P i).card:ℝ)
  letI := subset_law_probability n k hkn
  have np : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have kp : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i,hi⟩ := hused ⟨0,Nat.pos_of_ne_zero hempty⟩
  have degree_pos : 0 < (P i).card := Finset.card_pos.mpr ⟨_,hi⟩
  have cap_pos : (0:ℝ) < (ΔR:ℝ) := by exact_mod_cast degree_pos.trans_le (hΔR i)
  have edges_pos : 0 < edgeCount P := by
    unfold edgeCount
    exact degree_pos.trans_le (Finset.single_le_sum (f:=fun j => (P j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have mu_pos : 0 < dR P*(k:ℝ) := by
    unfold dR
    exact mul_pos (div_pos (by exact_mod_cast edges_pos) np) kp
  have bound : (r:ℝ) ≤ (k:ℝ)*(ΔR:ℝ) := by
    exact_mod_cast (lt_of_not_ge hlarge).le
  obtain ⟨t,ht,htexp⟩ := poisson_scaled mu_pos hrk cap_pos bound
  have hmean : ((k:ℝ)/n)*(∑ i,((P i).card:ℝ)) = dR P*(k:ℝ) := by
    unfold dR edgeCount
    push_cast
    ring
  have hm := degree_moment_le_exp hkn (fun i => ((P i).card:ℝ))
    (fun _ => Nat.cast_nonneg _) (ΔR:ℝ) cap_pos
    (fun i => by exact_mod_cast hΔR i) t ht
  rw [hmean] at hm
  calc
    _ ≤ (kSubsetLaw n k).real {S | (r:ℝ) ≤ X S} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S hs
      have h := ((show r < Lk P S from hs).trans_le (neighborhood_degree_sum P S)).le
      simpa only [Set.mem_setOf_eq,X,Nat.cast_le,Nat.cast_sum] using
        (show (r:ℝ) ≤ ((∑ i ∈ S,(P i).card : ℕ):ℝ) by exact_mod_cast h)
    _ ≤ Real.exp (-t*(r:ℝ)) * mgf X (kSubsetLaw n k) t :=
      measure_ge_le_exp_mul_mgf (X:=X) (r:ℝ) ht Integrable.of_finite
    _ ≤ Real.exp (-t*(r:ℝ)) *
        Real.exp (dR P*(k:ℝ)/(ΔR:ℝ)*(Real.exp (t*(ΔR:ℝ))-1)) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = Real.exp (dR P*(k:ℝ)/(ΔR:ℝ)*(Real.exp (t*(ΔR:ℝ))-1)-t*(r:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simpa [div_eq_mul_inv] using htexp

end ProdMomentConc.Regular

end

section -- Neighborhood


open MeasureTheory ProbabilityTheory

namespace ProdMomentConc.Regular

open OAI.LinearListHadwiger

theorem neighborhood_chromatic_tail {m n : ℕ} (P : Fin n → Finset (Fin m))
    (r k : ℕ) (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ))^2 *
        (2 / ((m : ℝ) * Fractional.number (auxGraph P))))) := by
  classical
  by_cases hempty : m = 0
  · subst m
    have zero (i : Fin n) : (P i).card ≤ 0 := by
      rw [Finset.eq_empty_of_isEmpty (P i)]
      simp
    rw [neighborhood_event_zero P zero (by simp)]
    exact Real.exp_nonneg _
  letI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hempty⟩⟩
  letI := subset_law_probability n k hkn
  let t : ℝ := (r:ℝ)-dR P*(k:ℝ)
  have tp : 0 < t := sub_pos.mpr hrk
  have hclass (J : Finset (Fin m)) (stable : Fractional.Stable (auxGraph P) J)
      (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
      (∫ S, Real.exp (∑ j ∈ J, w j*(neighborHit P j S - neighborCenter P k j))
        ∂(kSubsetLaw n k)) ≤ Real.exp ((∑ j ∈ J,(w j)^2)/8) := by
    simpa only [neighborHit, neighborCenter] using
      (centered_class_moment_le n k hkn J (dependencyNeighbors P)
        (neighborhood_stable_disjoint P stable) w (fun j _ => hw j) analytic_bernoulli)
  have bound := fractionalMoment_tail (kSubsetLaw n k) (auxGraph P)
    (neighborHit P) (neighborCenter P k) hclass t tp
  have threshold : (∑ j, neighborCenter P k j) + t ≤ (r:ℝ) := by
    dsimp [t]
    linarith [sum_clipped_centers_le P k]
  calc
    _ ≤ (kSubsetLaw n k).real {S | (∑ j, neighborCenter P k j) + t ≤
        ∑ j, neighborHit P j S} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S hs
      change (∑ j, neighborCenter P k j) + t ≤ ∑ j, neighborHit P j S
      rw [sum_hits_eq_neighborhood]
      exact threshold.trans (by exact_mod_cast (show r < Lk P S from hs).le)
    _ ≤ _ := by
      simpa only [Fintype.card_fin,t,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using bound

theorem neighborhood_tail_checked {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i) (r k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P))))) := by
  rcases le_total (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
      (2 / ((m : ℝ) * Fractional.number (auxGraph P))) with h | h
  · rw [max_eq_right h]
    exact neighborhood_chromatic_tail P r k hkn hrk
  · rw [max_eq_left h]
    exact neighborhood_degree_tail P ΔR hΔR hused r k hk hkn hrk

end ProdMomentConc.Regular

end

namespace ProdMomentConc

/-- **Lemma A.2 (ii), second estimate: the neighbourhood size.**
Saks, Srinivasan, Valieva, *Concentration from Product Moments via an Additional Element of
Randomness*, arXiv:2608.04125 (held version, sha256 5218e9d0…), Lemma A.2 (ii), p.34 (proof pp.35–36).

For the bipartite dependency graph (right degrees at most `ΔR`, every left vertex of positive
degree), a positive integer `k ≤ n`, `I` a uniformly random `k`-subset of `[n]`, and `r > d_R k`,
`ε_L := Pr[L_k > r]` satisfies `ln(1/ε_L) ≥ (r − d_R k)² max{1/(2kΔR²), 2/(mχ)}`, with `χ` the
fractional chromatic number of the auxiliary graph.

**Formalization Note.** Stated in the equivalent form
`Pr[L_k > r] ≤ exp(−(r − d_R k)² max{1/(2kΔR²), 2/(mχ)})`. `L_k = Lk P I`, `I ∼ kSubsetLaw n k`,
`d_R = dR P`, `χ = OAI.LinearListHadwiger.Fractional.number (auxGraph P)`; `r` is a natural number
as in the paper. -/
theorem _root_.solution {m n : ℕ} (P : Fin n → Finset (Fin m)) (ΔR : ℕ)
    (hΔR : ∀ i, (P i).card ≤ ΔR) (hused : ∀ j, ∃ i, j ∈ P i) (r k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hrk : dR P * (k : ℝ) < (r : ℝ)) :
    (kSubsetLaw n k).real {S | r < Lk P S} ≤
      Real.exp (-(((r : ℝ) - dR P * (k : ℝ)) ^ 2 *
        max (1 / (2 * (k : ℝ) * (ΔR : ℝ) ^ 2))
          (2 / ((m : ℝ) * OAI.LinearListHadwiger.Fractional.number (auxGraph P))))) := @ProdMomentConc.Regular.neighborhood_tail_checked m n P ΔR hΔR hused r k hk hkn hrk

end ProdMomentConc

#print axioms solution
