-- Prove2me | solution 1 for TemporalVoter.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:53:19.37859+00:00
-- url     : https://prove2.me/submissions/6b0f7198-2b79-45b6-90da-d5387279b373

import Definitions.hex_bd.hex_dd.Def_TemporalVoter_minoritySet
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1600000

private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem voterLaw_condExp_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω (t + 1)) | Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f y ∂stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  have hf : Measurable f := measurable_of_finite _
  have heval : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hf_int : Integrable (fun ω => f (ω (t + 1))) (voterLaw T k state) :=
    (Integrable.of_finite (μ := (voterLaw T k state).map _) (f := f)).comp_measurable heval
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (fun ω => f (ω (t + 1))) hf_int
  change (voterLaw T k state)[fun ω => f (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ heval _ , Kernel.map_traj_succ_self]
    rfl
  have hi := integral_map (μ := ρ) heval.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

private def zeroVote (q : Fin 2) : ℝ := if q = 0 then 1 else 0

private theorem vertexLaw_zero_vote {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (state : V → Fin 2) (v : V) :
    (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      (zeroVote (state v) + (∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) / T.d v) / 2 := by
  let : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have hstate : Measurable state := measurable_of_finite _
  let N := (T.G t).neighborFinset v
  have hd : 0 < T.d v := T.one_le_d v
  have hNcard : N.card = T.d v := by simp [N, T.degree_eq]
  have hN : N.Nonempty := card_pos.mp (hNcard.symm ▸ hd)
  have hs : MeasurableSet ({(0 : Fin 2)} : Set (Fin 2)) := MeasurableSet.singleton _
  have hind : zeroVote = ({(0 : Fin 2)} : Set (Fin 2)).indicator (fun _ => (1 : ℝ)) := by
    funext q
    simp [zeroVote, Set.indicator]
  have hi : (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      ((vertexLaw T t state v).toMeasure {0}).toReal := by
    rw [hind, integral_indicator_const 1 hs, measureReal_def, smul_eq_mul, mul_one]
  rw [hi]
  let p (copy : Bool) : PMF (Fin 2) :=
    if copy then (if h : N.Nonempty then (PMF.uniformOfFinset N h).map state else PMF.pure (state v))
    else PMF.pure (state v)
  change (((PMF.uniformOfFintype Bool).bind p).toMeasure {0}).toReal = _
  have hu : (univ : Finset Bool) = {false, true} := by decide
  rw [PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype, hu, Finset.sum_pair Bool.false_ne_true]
  simp only [p, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true,
    if_false, if_true, dif_pos hN]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [PMF.toMeasure_pure_apply _ _ hs,
    PMF.toMeasure_map_apply _ _ _ hstate hs,
    PMF.toMeasure_uniformOfFinset_apply hN _ (hstate hs), ENNReal.toReal_div, hNcard]
  simp only [ENNReal.toReal_natCast]
  have hcard : ((N.filter fun w => w ∈ state ⁻¹' ({0} : Set (Fin 2))).card : ℝ) =
      ∑ w ∈ N, zeroVote (state w) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : state w = 0 <;> simp [hw, zeroVote]
  rw [hcard]
  by_cases hv : state v = 0 <;> simp [zeroVote, hv] <;> ring

private theorem volume_as_votes {V : Type} [Fintype V] (T : TemporalGraph V) (state : V → Fin 2) :
    T.vol (opinionZeroSet state) = ∑ v, (T.d v : ℝ) * zeroVote (state v) := by
  unfold TemporalGraph.vol opinionZeroSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : state v = 0 <;> simp [zeroVote, hv]

private theorem stepLaw_volume {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (state : V → Fin 2) :
    ∫ y, T.vol (opinionZeroSet y) ∂stepLaw T t state = T.vol (opinionZeroSet state) := by
  simp_rw [volume_as_votes]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_const_mul]
  have hcoord (v : V) :
      (∫ y : V → Fin 2, zeroVote (y v) ∂stepLaw T t state) =
        ∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure := by
    have hmp := measurePreserving_eval (μ := fun v => (vertexLaw T t state v).toMeasure) v
    have he := integral_map (μ := stepLaw T t state) hmp.measurable.aemeasurable
      (measurable_of_finite zeroVote).aestronglyMeasurable
    change MeasurePreserving (Function.eval v) (stepLaw T t state)
      (vertexLaw T t state v).toMeasure at hmp
    rw [hmp.map_eq] at he
    exact he.symm
  simp_rw [hcoord, vertexLaw_zero_vote]
  have hsum : (∑ v, ∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) =
      ∑ w, (T.d w : ℝ) * zeroVote (state w) := by
    simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    calc
      (∑ v : V, if (T.G t).Adj v w then zeroVote (state w) else 0) =
          ∑ v ∈ (T.G t).neighborFinset w, zeroVote (state w) := by
        rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => by rw [SimpleGraph.adj_comm]
      _ = _ := by simp [nsmul_eq_mul, T.degree_eq]
  calc
    (∑ v, (T.d v : ℝ) * ((zeroVote (state v) +
          (∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) / T.d v) / 2)) =
        ∑ v, ((T.d v : ℝ) * zeroVote (state v) +
          ∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) / 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hn : (T.d v : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (T.one_le_d v))
      field_simp
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]; ring

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2) :
    Martingale (fun t ω => T.vol (opinionZeroSet (ω t)))
        (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)) (voterLaw T 2 σ₀) ∧
      Martingale (fun t ω => T.vol (opinionZeroSet (ω t))ᶜ)
        (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)) (voterLaw T 2 σ₀) := by
  have := voterLaw_probability T 2 σ₀
  let f (y : V → Fin 2) := T.vol (opinionZeroSet y)
  have hmeas (t : ℕ) : Measurable[Filtration.piLE (X := fun _ : ℕ => V → Fin 2) t]
      (fun ω : ℕ → V → Fin 2 => ω t) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    let i : ↥(Finset.Iic t) := ⟨t, Finset.mem_Iic.2 le_rfl⟩
    have h := measurable_pi_apply (X := fun _ : ↥(Finset.Iic t) => V → Fin 2) i
    exact h.comp (Measurable.of_comap_le le_rfl)
  have hint (t : ℕ) : Integrable (fun ω => f (ω t)) (voterLaw T 2 σ₀) := by
    let ev : (ℕ → V → Fin 2) → (V → Fin 2) := fun ω => ω t
    have he : Measurable ev := measurable_pi_apply t
    have hi : Integrable f ((voterLaw T 2 σ₀).map ev) := Integrable.of_finite
    exact hi.comp_measurable he
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin 2)
  have hvol : Martingale (fun t ω => f (ω t)) F (voterLaw T 2 σ₀) := by
    refine martingale_nat (μ := voterLaw T 2 σ₀) (𝒢 := F) (f := fun t ω => f (ω t))
      (fun t => ((measurable_of_finite f).comp (hmeas t)).stronglyMeasurable) hint ?_
    intro t
    exact (voterLaw_condExp_step T σ₀ t f).trans
      (ae_of_all _ fun ω => stepLaw_volume T t (ω t)) |>.symm
  refine ⟨hvol, ?_⟩
  have hcompl : (fun t (ω : ℕ → V → Fin 2) => T.vol (opinionZeroSet (ω t))ᶜ) =
      (fun _ _ => T.vol univ) - fun t ω => f (ω t) := by
    funext t ω
    change T.vol (opinionZeroSet (ω t))ᶜ = T.vol univ - T.vol (opinionZeroSet (ω t))
    unfold TemporalGraph.vol
    rw [← Finset.sum_add_sum_compl (s := opinionZeroSet (ω t))]
    ring
  rw [hcompl]
  exact (martingale_const F (voterLaw T 2 σ₀) (T.vol univ)).sub hvol
