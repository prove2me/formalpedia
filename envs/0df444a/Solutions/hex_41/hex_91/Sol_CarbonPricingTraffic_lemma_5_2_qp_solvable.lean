-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_2_qp_solvable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:58:08.80826+00:00
-- url     : https://prove2.me/submissions/d9afbc8a-de6b-4e36-8c47-1fdbd887b0db

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP
import Theorems.hex_c8.hex_1c.Thm_CarbonPricingTraffic_lemma_5_2_qp_optimum_is_equilibrium


namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The active part at load `z`, characterised by the breakpoints around `z`. -/
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- `piece e z` satisfies the breakpoint bounds. -/
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega

/-- On the closed part `[σ_{e,m}, σ_{e,m+1}]`, the travel time is the affine part `m`
(continuity at the right breakpoint). -/
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  -- a left neighbourhood of `σ = z` on which the active part is `m`
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.QP

open PANetwork

variable {N : PANetwork}

theorem sigma_zero (e : Fin N.nE) : N.sigma e 0 = 0 := by simp [PANetwork.sigma]

theorem sigma_succ (e : Fin N.nE) (k : Fin N.K) : N.sigma e k.succ = N.bp e k := by
  simp [PANetwork.sigma]

theorem sigma_nonneg (hN : N.WellFormed) (e : Fin N.nE) (k : Fin (N.K + 1)) :
    0 ≤ N.sigma e k := by
  unfold PANetwork.sigma; split_ifs
  · exact le_refl _
  · exact (hN.2.2.1 e _).le

theorem sigma_strictMono (hN : N.WellFormed) (e : Fin N.nE) : StrictMono (N.sigma e) := by
  intro k l hkl
  have hl : l.val ≠ 0 := by have := Fin.lt_def.1 hkl; omega
  unfold PANetwork.sigma
  rw [dif_neg hl]
  split_ifs with hk
  · exact hN.2.2.1 e _
  · exact hN.2.2.2.1 e (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hkl; omega))

/-- On segment `k`, the marginal segment cost is the edge cost at `σ_{e,k} + y`. -/
theorem seg_marginal (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y : ℝ)
    (hy : 0 ≤ y) (hcap : ∀ j : Fin N.K, j.val = k.val → y ≤ N.segCap e j) :
    N.slope e k * y + N.edgeCost e t (N.sigma e k) = N.edgeCost e t (N.sigma e k + y) := by
  have hlo : ∀ z, N.sigma e k ≤ z → ∀ j : Fin N.K, j.val + 1 = k.val → N.bp e j ≤ z := by
    intro z hz j hj
    have : N.sigma e k = N.bp e j := by
      unfold PANetwork.sigma; rw [dif_neg (by omega)]; congr 1; ext; simp; omega
    linarith
  have hhi : ∀ z, z ≤ N.sigma e k + y → ∀ j : Fin N.K, j.val = k.val → z ≤ N.bp e j := by
    intro z hz j hj
    have h1 := hcap j hj
    have h2 : N.segCap e j = N.bp e j - N.sigma e k := by
      simp only [PANetwork.segCap, sigma_succ]
      congr 2; ext; simp [hj]
    linarith
  have hs0 := sigma_nonneg hN e k
  have e1 := L53.travelCost_on_part hN e k (N.sigma e k) hs0 (hlo _ le_rfl) (hhi _ (by linarith))
  have e2 := L53.travelCost_on_part hN e k (N.sigma e k + y) (by linarith) (hlo _ (by linarith))
    (hhi _ le_rfl)
  simp only [PANetwork.edgeCost, e1, e2]; ring

theorem segCost_diff (t : ℝ) (e : Fin N.nE) (k : Fin (N.K + 1)) (y h : ℝ) :
    N.segCost t e k (y + h) - N.segCost t e k y =
      h * (N.slope e k * y + N.edgeCost e t (N.sigma e k)) + N.slope e k / 2 * h ^ 2 := by
  simp only [PANetwork.segCost]; ring

/-- A short step along a direction of negative slope decreases a quadratic. -/
theorem small_step (D A s : ℝ) (hD : D < 0) (hA : 0 ≤ A) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ s ∧ δ * D + δ ^ 2 * A < 0 := by
  refine ⟨min s (-D / (A + 1)), lt_min hs (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
  set δ := min s (-D / (A + 1))
  have hδ0 : 0 < δ := lt_min hs (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ -D / (A + 1) := min_le_right _ _
  have hδ2 : δ * (A + 1) ≤ -D := by rwa [le_div_iff₀ (by linarith)] at hδ1
  nlinarith

/-- Telescoping: full segments below `k` carry exactly `σ_{e,k}`. -/
theorem sum_caps (e : Fin N.nE) (k : Fin (N.K + 1)) :
    ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) = N.sigma e k := by
  let σ' : ℕ → ℝ := fun n => if h : n < N.K + 1 then N.sigma e ⟨n, h⟩ else 0
  have hcap : ∀ j : Fin N.K, N.segCap e j = σ' (j.val + 1) - σ' j.val := by
    intro j
    simp only [PANetwork.segCap, σ', dif_pos (show j.val + 1 < N.K + 1 by omega),
      dif_pos (show j.val < N.K + 1 by omega)]
    rfl
  have hsum : ∑ j : Fin N.K, (if j.val < k.val then N.segCap e j else 0) =
      ∑ n ∈ Finset.range k.val, (σ' (n + 1) - σ' n) := by
    rw [Finset.sum_fin_eq_sum_range]
    rw [← Finset.sum_range_add_sum_Ico _ (show k.val ≤ N.K by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico k.val N.K) (fun n hn => by
      rw [Finset.mem_Ico] at hn; simp [show n < N.K by omega, show ¬ n < k.val by omega]), add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp [show n < N.K by omega, hn, hcap]
  rw [hsum, Finset.sum_range_sub]
  simp only [σ', dif_pos k.2, dif_pos (show 0 < N.K + 1 by omega)]
  rw [show (⟨0, _⟩ : Fin (N.K + 1)) = 0 from rfl, sigma_zero, sub_zero]

end CarbonPricingTraffic.QP

namespace CarbonPricingTraffic.QPE

open PANetwork

variable {N : PANetwork}

theorem load_continuous (e : Fin N.nE) : Continuous fun x : N.PFlow => N.load x e :=
  continuous_finsetSum _ fun ip _ => by
    by_cases h : e ∈ ip.2.1
    · simp only [h, if_true]; exact continuous_apply ip
    · simp only [h, if_false]; exact continuous_const

theorem load_le_total (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (e : Fin N.nE) : N.load x e ≤ ∑ i, N.dem i := by
  obtain ⟨hx0, hxd⟩ : (∀ ip, 0 ≤ x ip) ∧ ∀ i', ∑ p' : N.SPath i', x ⟨i', p'⟩ = N.dem i' := hx
  calc N.load x e ≤ ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip :=
        Finset.sum_le_sum fun ip _ => by split_ifs; exacts [le_rfl, hx0 ip]
    _ = ∑ i, N.dem i := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hxd i

theorem load_nonneg {x : N.PFlow} (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx ip, le_rfl]

theorem segCap_pos (hN : N.WellFormed) (e : Fin N.nE) (k : Fin N.K) : 0 < N.segCap e k := by
  unfold PANetwork.segCap
  have := QP.sigma_strictMono hN e (Fin.castSucc_lt_succ (i := k))
  linarith

theorem qpFeasible_closed (hN : N.WellFormed) : IsClosed (N.qpFeasible hN) := by
  have hf : IsClosed {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) | z.1 ∈ (N.toInst hN).feasible} :=
    (Aux.feasible_closed (N.toInst hN)).preimage continuous_fst
  have hl : IsClosed {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) |
      ∀ e, N.load z.1 e = ∑ k, z.2 e k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_eq ((load_continuous e).comp continuous_fst)
      (continuous_finsetSum _ fun k _ => (continuous_apply k).comp
        ((continuous_apply e).comp continuous_snd))
  have hn : IsClosed {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) | ∀ e k, 0 ≤ z.2 e k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun k => isClosed_le continuous_const
      ((continuous_apply k).comp ((continuous_apply e).comp continuous_snd))
  have hc : IsClosed {z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) |
      ∀ e (k : Fin N.K), z.2 e k.castSucc ≤ N.segCap e k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun k => isClosed_le
      ((continuous_apply _).comp ((continuous_apply e).comp continuous_snd)) continuous_const
  have : N.qpFeasible hN = {z | z.1 ∈ (N.toInst hN).feasible} ∩
      ({z | ∀ e, N.load z.1 e = ∑ k, z.2 e k} ∩
        ({z | ∀ e k, 0 ≤ z.2 e k} ∩ {z | ∀ e (k : Fin N.K), z.2 e k.castSucc ≤ N.segCap e k})) := by
    ext z; rfl
  rw [this]
  exact hf.inter (hl.inter (hn.inter hc))

theorem qpFeasible_compact (hN : N.WellFormed) : IsCompact (N.qpFeasible hN) := by
  set Dt := ∑ i, N.dem i
  have hK : IsCompact ((N.toInst hN).feasible ×ˢ
      Set.Icc (0 : Fin N.nE → Fin (N.K + 1) → ℝ) (fun _ _ => Dt)) :=
    (Aux.feasible_compact (N.toInst hN)).prod isCompact_Icc
  refine hK.of_isClosed_subset (qpFeasible_closed hN) fun z hz => ?_
  obtain ⟨hx, hload, hnn, -⟩ := hz
  refine ⟨hx, fun e k => hnn e k, fun e k => ?_⟩
  calc z.2 e k ≤ ∑ k', z.2 e k' :=
        Finset.single_le_sum (f := fun k' => z.2 e k') (fun k' _ => hnn e k') (Finset.mem_univ k)
    _ = N.load z.1 e := (hload e).symm
    _ ≤ Dt := load_le_total hN hx e

theorem qpFeasible_nonempty (hN : N.WellFormed) : (N.qpFeasible hN).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := Aux.feasible_nonempty (N.toInst hN)
  refine ⟨(x, fun e k => if k = Fin.last N.K then N.load x e else 0), hx, fun e => ?_,
    fun e k => ?_, fun e k => ?_⟩
  · simp
  · dsimp only; split_ifs
    · exact load_nonneg hx.1 e
    · exact le_rfl
  · dsimp only
    rw [if_neg (Fin.castSucc_lt_last k).ne]
    exact (segCap_pos hN e k).le

theorem qpObj_continuous (t : ℝ) :
    Continuous fun z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) => N.qpObj t z.2 := by
  unfold PANetwork.qpObj PANetwork.segCost
  refine continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun k _ => ?_
  have h : Continuous fun z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ) => z.2 e k :=
    (continuous_apply k).comp ((continuous_apply e).comp continuous_snd)
  exact (continuous_const.mul (h.pow 2)).add (continuous_const.mul h)

theorem qp_exists_min (hN : N.WellFormed) (t : ℝ) :
    ∃ z ∈ N.qpFeasible hN, ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2 := by
  obtain ⟨z, hz, hmin⟩ := (qpFeasible_compact hN).exists_isMinOn (qpFeasible_nonempty hN)
    (qpObj_continuous t).continuousOn
  exact ⟨z, hz, fun z' hz' => hmin hz'⟩

end CarbonPricingTraffic.QPE

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) :
    ∃ z ∈ N.qpFeasible hN, (∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2) ∧
      z.1 ∈ N.WEq hN t := by
  obtain ⟨z, hz, hmin⟩ := QPE.qp_exists_min hN t
  exact ⟨z, hz, hmin, lemma_5_2_qp_optimum_is_equilibrium N hN t ht z hz hmin⟩
