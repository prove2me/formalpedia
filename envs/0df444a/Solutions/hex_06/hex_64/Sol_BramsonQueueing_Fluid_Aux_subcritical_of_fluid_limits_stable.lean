-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.subcritical_of_fluid_limits_stable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:02.594549+00:00
-- url     : https://prove2.me/submissions/f1547080-8de2-45d7-a952-ae7be30c97de

import Theorems.hex_06.hex_28.Thm_BramsonQueueing_Fluid_proposition_4_12
import Theorems.hex_03.hex_78.Thm_BramsonQueueing_Fluid_Aux_primitive_good_ae

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid Matrix

namespace BQ3_SUB

variable {K J : ℕ}

lemma pow_nonneg' (d : NetworkData K J) (m : ℕ) (k l : Fin K) :
    0 ≤ (d.routing.transpose ^ m) k l := by
  induction m generalizing k l with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih k j) (by
      rw [Matrix.transpose_apply]; exact d.routing_nonneg _ _)

lemma Q_nonneg (d : NetworkData K J) (k l : Fin K) : 0 ≤ routingPotential d k l :=
  tsum_nonneg fun m => pow_nonneg' d m k l

lemma Q_diag (d : NetworkData K J) (k : Fin K) : 1 ≤ routingPotential d k k := by
  have h := (d.routing_open k k).le_tsum 0 (fun m _ => pow_nonneg' d m k k)
  simpa [routingPotential] using h

lemma geom_sum_succ (M : Matrix (Fin K) (Fin K) ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), M ^ i) = 1 + M * ∑ i ∈ Finset.range m, M ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma mulVec_mono (d : NetworkData K J) (u v : Fin K → ℝ) (h : ∀ k, u k ≤ v k) (k : Fin K) :
    (d.routing.transpose *ᵥ u) k ≤ (d.routing.transpose *ᵥ v) k := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l)
    (by rw [Matrix.transpose_apply]; exact d.routing_nonneg _ _)

lemma lower_bound (d : NetworkData K J) (D b : Fin K → ℝ) (hD0 : ∀ k, 0 ≤ D k)
    (hD : ∀ k, D k = b k + ∑ l, d.routing l k * D l) (k : Fin K) :
    ∑ l, routingPotential d k l * b l ≤ D k := by
  set M := d.routing.transpose with hM
  have hrec : ∀ m, ∀ k, ((∑ i ∈ Finset.range m, M ^ i) *ᵥ b) k ≤ D k := by
    intro m
    induction m with
    | zero => intro k; simp [hD0 k]
    | succ m ih =>
      intro k
      rw [geom_sum_succ, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have h2 := mulVec_mono d _ _ ih k
      rw [hD k]
      simp only [Pi.add_apply]
      have : (M *ᵥ D) k = ∑ l, d.routing l k * D l := by
        simp [hM, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      linarith
  have hlim : Tendsto (fun m => ((∑ i ∈ Finset.range m, M ^ i) *ᵥ b) k) atTop
      (𝓝 (∑ l, routingPotential d k l * b l)) := by
    have : (fun m => ((∑ i ∈ Finset.range m, M ^ i) *ᵥ b) k) =
        fun m => ∑ l, (∑ i ∈ Finset.range m, (M ^ i) k l) * b l := by
      funext m; simp [Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [this]
    refine tendsto_finsetSum _ fun l _ => ?_
    exact ((d.routing_open k l).hasSum.tendsto_sum_nat).mul_const _
  exact le_of_tendsto' hlim fun m => hrec m k

theorem traffic_lt (d : NetworkData K J) (q : SixPath K J) (hq : BasicFluid d q)
    (k0 : Fin K) (hZ0 : ∀ k, q.Z 0 k = if k = k0 then 1 else 0) (t : ℝ≥0) (ht : 0 < t)
    (hZt : q.Z t = 0) : traffic d (d.station k0) < 1 := by
  obtain ⟨hreg, hA, hZ, hW, hst, hni, hT⟩ := hq
  set D := q.D t with hDdef
  have hD0 : ∀ k, 0 ≤ D k := fun k => (hreg.1 t k).2.1
  have hD : ∀ k, D k = (q.Z 0 k + d.alpha k * t) + ∑ l, d.routing l k * D l := by
    intro k
    have h1 := hZ t k
    rw [hZt] at h1
    have h2 := hA t k
    simp only [Pi.zero_apply] at h1
    rw [hDdef]; linarith
  have hlb := lower_bound d D (fun k => q.Z 0 k + d.alpha k * t) hD0 hD
  set j := d.station k0
  set F := Finset.univ.filter (fun k => d.station k = j)
  have hk0F : k0 ∈ F := by simp [F, j]
  have hTsum : ∑ k ∈ F, d.meanService k * D k ≤ (t : ℝ) := by
    have := hst t j
    have hY := (hreg.2.1 t j).2
    have : ∑ k ∈ F, q.T t k ≤ (t : ℝ) := by linarith
    calc ∑ k ∈ F, d.meanService k * D k = ∑ k ∈ F, q.T t k :=
          Finset.sum_congr rfl fun k _ => (hT t k).symm
      _ ≤ _ := this
  have hterm : ∀ k ∈ F, d.meanService k * (routingPotential d k k0 + t * totalArrival d k)
      ≤ d.meanService k * D k := by
    intro k _
    refine mul_le_mul_of_nonneg_left ?_ (d.meanService_pos k).le
    refine le_trans (le_of_eq ?_) (hlb k)
    simp only [hZ0, mul_add, Finset.sum_add_distrib, totalArrival, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l _ => by ring
  have hsplit : ∑ k ∈ F, d.meanService k * (routingPotential d k k0 + t * totalArrival d k) =
      (∑ k ∈ F, d.meanService k * routingPotential d k k0) + t * traffic d j := by
    simp only [mul_add, Finset.sum_add_distrib, traffic, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpos : 0 < ∑ k ∈ F, d.meanService k * routingPotential d k k0 := by
    have hle := Finset.single_le_sum (f := fun k => d.meanService k * routingPotential d k k0)
      (fun k _ => mul_nonneg (d.meanService_pos k).le (Q_nonneg d k k0)) hk0F
    have : 0 < d.meanService k0 * routingPotential d k0 k0 :=
      mul_pos (d.meanService_pos k0) (lt_of_lt_of_le one_pos (Q_diag d k0))
    exact lt_of_lt_of_le this hle
  have := Finset.sum_le_sum hterm
  rw [hsplit] at this
  have htpos : (0 : ℝ) < t := ht
  have : (t : ℝ) * traffic d j < t * 1 := by linarith
  exact lt_of_mul_lt_mul_left this htpos.le

end BQ3_SUB
namespace BQ3_SUB
variable {K J : ℕ}

noncomputable def stData (d : NetworkData K J) (k0 : Fin K) (i : ℕ) : StateData K where
  jobs := List.replicate (i+1) (k0, 0)
  u := fun k => if k ∈ d.external then 1 else 0
  v := fun k => if k = k0 then 1 else 0
  r := fun k => if k = k0 then 1 else 0

lemma qc_stData (d : NetworkData K J) (k0 : Fin K) (i : ℕ) (k : Fin K) :
    queueCount (stData d k0 i) k = if k = k0 then i+1 else 0 := by
  unfold queueCount stData
  simp only [List.filter_replicate]
  by_cases h : k = k0
  · subst h; simp
  · have : ¬ (k0 = k) := fun e => h e.symm
    simp [h, this]

lemma valid_stData (d : NetworkData K J) (k0 : Fin K) (i : ℕ) :
    ValidState d (stData d k0 i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [stData]
    rw [List.pairwise_replicate]
    right; right; exact ⟨rfl, le_rfl⟩
  · intro k
    simp only [stData]
    constructor
    · intro hk; simp [hk]
    · intro hk; simp [hk]
  · intro k
    rw [qc_stData]
    by_cases h : k = k0
    · subst h; simp [stData]
    · simp [h, stData]
  · intro j ⟨k, hkj, hk⟩
    rw [qc_stData] at hk
    have hk0 : k = k0 := by by_contra h; simp [h] at hk
    subst hk0
    simp only [stData]
    rw [Finset.sum_ite_eq']
    simp [hkj]

end BQ3_SUB
namespace BQ3_SUB

variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

noncomputable def xs (n : HLNetwork d S Ω) (k0 : Fin K) (i : ℕ) : S :=
  n.states.coordinates.symm ⟨stData d k0 i, valid_stData d k0 i⟩

lemma coords_xs (n : HLNetwork d S Ω) (k0 : Fin K) (i : ℕ) :
    (n.states.coordinates (xs n k0 i)).1 = stData d k0 i := by
  simp [xs]

lemma admissible (n : HLNetwork d S Ω) (k0 : Fin K) (g : ℕ → ℕ)
    (hg : Tendsto g atTop atTop) :
    AdmissibleScaling n (fun i => ((g i : ℝ≥0) + 1)) (fun i => xs n k0 (g i)) := by
  have hreal : Tendsto (fun i => ((g i : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hg)
  have hcoe : ∀ i, (((g i : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (g i : ℝ) + 1 := by intro i; simp
  refine ⟨fun i => by positivity, ?_, ⟨1, fun i => ?_⟩, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun i => le_self_add) ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp hg)
  · rw [hcoe]
    simp only [HLNetwork.zMass, coords_xs, stData, List.length_replicate]
    rw [div_le_one (by positivity)]; push_cast; exact le_rfl
  · simp only [hcoe, HLNetwork.uMass, coords_xs, stData]
    exact tendsto_const_nhds.div_atTop hreal
  · simp only [hcoe, HLNetwork.vMass, coords_xs, stData]
    exact tendsto_const_nhds.div_atTop hreal

theorem main (n : HLNetwork d S Ω) (h : FluidLimitsStable n) : Subcritical d := by
  intro j
  obtain ⟨k0, hk0⟩ := d.station_surjective j
  subst hk0
  have := n.primitives.probability
  obtain ⟨ω, hω⟩ : ∃ ω, PrimitiveGood n.primitives ω :=
    (Aux.primitive_good_ae n.primitives).exists
  have hadm := admissible n k0 id tendsto_id
  obtain ⟨r, hr, q, huoc, hbasic⟩ := (proposition_4_12 n).1 ω hω _ _ hadm

  have hfl : IsFluidLimit n q := by
    refine ⟨ω, hω, fun i => ((r i : ℝ≥0) + 1), fun i => xs n k0 (r i),
      admissible n k0 r hr.tendsto_atTop, ?_⟩
    exact huoc

  have hZ0 : ∀ k, q.Z 0 k = if k = k0 then 1 else 0 := by
    intro k
    have hval : ∀ i, (scaleSix (((r i : ℕ) : ℝ≥0) + 1) (n.path (xs n k0 (r i)) ω)).Z 0 k =
        if k = k0 then 1 else 0 := by
      intro i
      simp only [scaleSix, mul_zero, id]
      rw [((n.count_identification _ ω hω 0 k)).2.2, n.initial _ ω hω, coords_xs, qc_stData]
      split_ifs
      · push_cast; field_simp
      · simp
    by_contra hne
    have hε : 0 < |q.Z 0 k - (if k = k0 then 1 else 0)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n₀, hn₀⟩ := huoc 0 _ hε
    have := ((hn₀ n₀ le_rfl 0 le_rfl).1 k).2.2.2
    simp only [id] at this
    rw [hval n₀] at this
    rw [abs_sub_comm] at this
    exact lt_irrefl _ this
  have hmass : mass (q.Z 0) = 1 := by
    simp only [mass, hZ0]
    rw [Finset.sum_eq_single k0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ k0) h
  obtain ⟨N, hN, hNq⟩ := h
  have hZt := hNq q hfl N.toNNReal (by rw [hmass, mul_one, Real.coe_toNNReal _ hN.le])
  exact traffic_lt d q hbasic k0 hZ0 N.toNNReal (Real.toNNReal_pos.mpr hN) hZt

end BQ3_SUB

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (h : FluidLimitsStable n) : Subcritical d :=
  BQ3_SUB.main n h
