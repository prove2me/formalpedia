-- Prove2me | solution 1 for AutobidInapprox.proposition_2_4_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:58.828669+00:00
-- url     : https://prove2.me/submissions/b5181058-5e59-41f7-99d4-90f937d8ec29

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Theorems.hex_f8.hex_a6.Thm_FanGlicksberg_kakutani_fan_glicksberg

noncomputable section
open Classical
open AutobidInapprox Filter Topology

namespace P24

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_price (i : N) (j : S) : Continuous (fun m : N → ℝ => I.price m i j) := by
  unfold Instance.price Instance.highestOther Instance.bid
  exact continuous_const.max (continuous_fold_max I j _)

/-- Clamping to `[1, M]`. -/
def clampM (M t : ℝ) : ℝ := max 1 (min M t)

/-- Surplus of autobidder `i`. -/
def surplus (m : N → ℝ) (x : N → S → ℝ) (i : N) : ℝ :=
  ∑ j, x i j * I.val i j - ∑ j, x i j * I.price m i j

def F (z : (N → ℝ) × (N → S → ℝ)) : N → ℝ := fun i => clampM I.M (z.1 i + surplus I z.1 z.2 i)

theorem continuous_F : Continuous (F I) := by
  apply continuous_pi; intro i
  unfold F clampM surplus
  have hp : ∀ j, Continuous fun z : (N → ℝ) × (N → S → ℝ) => I.price z.1 i j :=
    fun j => (continuous_price I i j).comp continuous_fst
  fun_prop

/-- Allocations giving items only to highest bidders. -/
def Xset (m : N → ℝ) : Set (N → S → ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧ ∀ i j, 0 < x i j → I.IsTopBid m i j}

def Kset : Set ((N → ℝ) × (N → S → ℝ)) :=
  {z | (∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M) ∧ (∀ i j, 0 ≤ z.2 i j) ∧ ∀ j, ∑ i, z.2 i j = 1}

def Phi (z : (N → ℝ) × (N → S → ℝ)) : Set ((N → ℝ) × (N → S → ℝ)) :=
  ({F I z} : Set (N → ℝ)) ×ˢ Xset I z.1

theorem clampM_mem (hM : 1 ≤ I.M) (t : ℝ) : 1 ≤ clampM I.M t ∧ clampM I.M t ≤ I.M := by
  unfold clampM
  exact ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

theorem x_le_one {x : N → S → ℝ} (h0 : ∀ i j, 0 ≤ x i j) (h1 : ∀ j, ∑ i, x i j = 1)
    (i : N) (j : S) : x i j ≤ 1 := by
  rw [← h1 j]
  exact Finset.single_le_sum (fun i _ => h0 i j) (Finset.mem_univ i)

theorem isClosed_Kset : IsClosed (Kset I) := by
  have h1 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const)
  have h2 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ i j, 0 ≤ z.2 i j} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have h3 : IsClosed {z : (N → ℝ) × (N → S → ℝ) | ∀ j, ∑ i, z.2 i j = 1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ =>
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have : Kset I = {z : (N → ℝ) × (N → S → ℝ) | ∀ i, 1 ≤ z.1 i ∧ z.1 i ≤ I.M} ∩
      ({z | ∀ i j, 0 ≤ z.2 i j} ∩ {z | ∀ j, ∑ i, z.2 i j = 1}) := by
    ext z; simp [Kset]
  rw [this]; exact h1.inter (h2.inter h3)

theorem isCompact_Kset : IsCompact (Kset I) := by
  have hc : IsCompact ((Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : N => Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_Kset I) ?_
  rintro ⟨m, x⟩ ⟨hm, h0, h1⟩
  refine ⟨fun i _ => hm i, fun i _ j _ => ⟨h0 i j, x_le_one h0 h1 i j⟩⟩

theorem convex_Kset : Convex ℝ (Kset I) := by
  rintro ⟨m, x⟩ ⟨hm, h0, h1⟩ ⟨m', x'⟩ ⟨hm', h0', h1'⟩ a b ha hb hab
  refine ⟨fun i => ?_, fun i j => ?_, fun j => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hm i; have := hm' i
    constructor <;> nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h0 i j; have := h0' i j
    positivity
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1 j, h1' j]; linarith

theorem convex_Xset (m : N → ℝ) : Convex ℝ (Xset I m) := by
  rintro x ⟨h0, h1, ht⟩ x' ⟨h0', h1', ht'⟩ a b ha hb hab
  refine ⟨fun i j => ?_, fun j => ?_, fun i j hpos => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h0 i j; have := h0' i j; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1 j, h1' j]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
    by_cases hx : 0 < x i j
    · exact ht i j hx
    · by_cases hx' : 0 < x' i j
      · exact ht' i j hx'
      · push_neg at hx hx'
        nlinarith [mul_nonneg ha (h0 i j), mul_nonneg hb (h0' i j)]

theorem isClosed_Xset (m : N → ℝ) : IsClosed (Xset I m) := by
  have h2 : ∀ i j, IsClosed {x : N → S → ℝ | 0 < x i j → I.IsTopBid m i j} := by
    intro i j
    by_cases h : I.IsTopBid m i j
    · simp [h]
    · have : {x : N → S → ℝ | 0 < x i j → I.IsTopBid m i j} = {x | x i j ≤ 0} := by
        ext x; simp only [Set.mem_setOf_eq]; constructor
        · intro hx; by_contra hc; push_neg at hc; exact h (hx hc)
        · intro hx hc; linarith
      rw [this]
      exact isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have : Xset I m = {x : N → S → ℝ | ∀ i j, 0 ≤ x i j} ∩ ({x | ∀ j, ∑ i, x i j = 1} ∩
      ⋂ i, ⋂ j, {x | 0 < x i j → I.IsTopBid m i j}) := by
    ext x; simp [Xset]
  rw [this]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_iInter fun i => isClosed_iInter fun j => h2 i j))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
      continuous_const

theorem Xset_nonempty [Nonempty N] (m : N → ℝ) : (Xset I m).Nonempty := by
  have hmax : ∀ j : S, ∃ i ∈ (Finset.univ : Finset N), ∀ i' ∈ (Finset.univ : Finset N),
      I.bid m i' j ≤ I.bid m i j := fun j =>
    Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  choose g _ hg using hmax
  refine ⟨fun i j => if i = g j then 1 else 0, fun i j => by dsimp only; split_ifs <;> norm_num,
    fun j => by simp, fun i j hpos => ?_⟩
  have : i = g j := by by_contra h; simp [h] at hpos
  subst this
  exact fun i' => hg j i' (Finset.mem_univ _)

theorem Phi_sub (hM : 1 ≤ I.M) (z : (N → ℝ) × (N → S → ℝ)) : Phi I z ⊆ Kset I := by
  rintro ⟨m', x'⟩ ⟨hm', h0, h1, _⟩
  simp only [Set.mem_singleton_iff] at hm'
  refine ⟨fun i => ?_, h0, h1⟩
  rw [hm']; exact clampM_mem I hM _

theorem Phi_uhc (hM : 1 ≤ I.M) : UpperHemicontinuousOn (Phi I) (Kset I) := by
  intro z₀ _
  apply UpperHemicontinuousAt.upperHemicontinuousWithinAt
  apply UpperHemicontinuousAt.of_sequences (isCompact_Kset I).isSeqCompact
    (Eventually.of_forall fun z => Phi_sub I hM z)
  intro z hz w hw w₀ hw₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first component
    show w₀.1 ∈ ({F I z₀} : Set (N → ℝ))
    rw [Set.mem_singleton_iff]
    have h1 : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto _).comp hw₀
    have h2 : Tendsto (fun n => (w n).1) atTop (𝓝 (F I z₀)) := by
      have : (fun n => (w n).1) = fun n => F I (z n) := by
        funext n; exact Set.mem_singleton_iff.1 (hw n).1
      rw [this]; exact ((continuous_F I).tendsto _).comp hz
    exact tendsto_nhds_unique h1 h2
  · intro i j
    have ht : Tendsto (fun n => (w n).2 i j) atTop (𝓝 (w₀.2 i j)) :=
      ((show Continuous fun z : (N → ℝ) × (N → S → ℝ) => z.2 i j by fun_prop).tendsto _).comp hw₀
    exact ge_of_tendsto' ht fun n => (hw n).2.1 i j
  · intro j
    have ht : Tendsto (fun n => ∑ i, (w n).2 i j) atTop (𝓝 (∑ i, w₀.2 i j)) :=
      ((show Continuous fun z : (N → ℝ) × (N → S → ℝ) => ∑ i, z.2 i j by fun_prop).tendsto _).comp
        hw₀
    have : (fun n => ∑ i, (w n).2 i j) = fun _ => (1 : ℝ) := by
      funext n; exact (hw n).2.2.1 j
    rw [this] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro i j hpos i'
    have ht : Tendsto (fun n => (w n).2 i j) atTop (𝓝 (w₀.2 i j)) :=
      ((show Continuous fun z : (N → ℝ) × (N → S → ℝ) => z.2 i j by fun_prop).tendsto _).comp hw₀
    have hev : ∀ᶠ n in atTop, 0 < (w n).2 i j := ht.eventually (lt_mem_nhds hpos)
    have hb : ∀ i'' : N, Tendsto (fun n => I.bid (z n).1 i'' j) atTop (𝓝 (I.bid z₀.1 i'' j)) := by
      intro i''
      unfold Instance.bid
      exact ((((continuous_apply i'').comp continuous_fst).mul continuous_const).tendsto _).comp hz
    exact le_of_tendsto_of_tendsto (hb i') (hb i)
      (hev.mono fun n hn => (hw n).2.2.2 i j hn i')

theorem price_eq (hNR : I.NoReserve) (m : N → ℝ) (i : N) (j : S) :
    I.price m i j = I.highestOther m i j := by
  unfold Instance.price Instance.effReserve
  rw [hNR.1 j, hNR.2 i j, max_self]
  apply max_eq_right
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem price_nonneg (hNR : I.NoReserve) (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.price m i j := by
  rw [price_eq I hNR]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem price_le_bid (hNR : I.NoReserve) (hv0 : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (i : N)
    (hm : 0 ≤ m i) (j : S) (ht : I.IsTopBid m i j) : I.price m i j ≤ m i * I.val i j := by
  rw [price_eq I hNR]
  unfold Instance.highestOther
  exact (Finset.fold_max_le _).2 ⟨mul_nonneg hm (hv0 i j), fun i' _ => ht i'⟩

theorem pay_le (hNR : I.NoReserve) (hv0 : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (i : N) (hm : 0 ≤ m i) (hx : x ∈ Xset I m) :
    ∑ j, x i j * I.price m i j ≤ m i * ∑ j, x i j * I.val i j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases (hx.1 i j).lt_or_eq with h | h
  · calc x i j * I.price m i j ≤ x i j * (m i * I.val i j) :=
          mul_le_mul_of_nonneg_left (price_le_bid I hNR hv0 m i hm j (hx.2.2 i j h)) (hx.1 i j)
      _ = m i * (x i j * I.val i j) := by ring
  · rw [← h]; simp

end P24

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) : ∃ (m : N → ℝ) (x : N → S → ℝ), I.IsEquilibrium m x := by
  obtain ⟨hv0, hM, _, _⟩ := hV
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨fun _ => 1, fun _ _ => 0, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun j => ⟨by simp, fun _ i => isEmptyElim i⟩, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  · have hKne : (P24.Kset I).Nonempty := by
      refine ⟨(fun _ => 1, fun i _ => if i = Classical.arbitrary N then 1 else 0),
        fun _ => ⟨le_rfl, hM⟩, fun i j => ?_, fun j => by simp⟩
      dsimp only; split_ifs <;> norm_num
    obtain ⟨⟨m, x⟩, _, hz⟩ := FanGlicksberg.kakutani_fan_glicksberg (P24.Kset I) hKne
      (P24.isCompact_Kset I) (P24.convex_Kset I) (P24.Phi I) (P24.Phi_uhc I hM)
      (fun z _ => P24.Phi_sub I hM z)
      (fun z _ => ⟨(P24.F I z, (P24.Xset_nonempty I z.1).some), rfl,
        (P24.Xset_nonempty I z.1).some_mem⟩)
      (fun z _ => (convex_singleton _).prod (P24.convex_Xset I _))
      (fun z _ => isClosed_singleton.prod (P24.isClosed_Xset I _))
    obtain ⟨hmF, hx⟩ := hz
    simp only [Set.mem_singleton_iff] at hmF hx
    have hmi : ∀ i, m i = P24.clampM I.M (m i + P24.surplus I m x i) := fun i =>
      congrFun hmF i
    have hrange : ∀ i, 1 ≤ m i ∧ m i ≤ I.M := fun i => by
      rw [hmi i]; exact P24.clampM_mem I hM _
    -- surplus analysis
    have hs : ∀ i, 0 ≤ P24.surplus I m x i ∧ (m i ≠ I.M → P24.surplus I m x i = 0) := by
      intro i
      have hpay := P24.pay_le I hNR hv0 m x i (by linarith [(hrange i).1]) hx
      have hV0 : 0 ≤ ∑ j, x i j * I.val i j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hx.1 i j) (hv0 i j)
      have hc := hmi i
      unfold P24.clampM at hc
      set s := P24.surplus I m x i with hsdef
      have hsurp : s = ∑ j, x i j * I.val i j - ∑ j, x i j * I.price m i j := rfl
      by_cases hlo : m i + s < 1
      · exfalso
        have : min I.M (m i + s) < 1 := lt_of_le_of_lt (min_le_right _ _) hlo
        rw [max_eq_left this.le] at hc
        have hge : (1 - m i) * ∑ j, x i j * I.val i j ≤ s := by rw [hsurp]; nlinarith
        rw [hc] at hge; simp at hge; linarith
      · push_neg at hlo
        have hmin : 1 ≤ min I.M (m i + s) := le_min hM hlo
        rw [max_eq_right hmin] at hc
        by_cases hhi : m i + s ≤ I.M
        · rw [min_eq_right hhi] at hc
          exact ⟨by linarith, fun _ => by linarith⟩
        · push_neg at hhi
          rw [min_eq_left hhi.le] at hc
          exact ⟨by linarith, fun h => absurd hc h⟩
    refine ⟨m, x, hrange, fun i j => ⟨hx.1 i j, P24.x_le_one hx.1 hx.2.1 i j⟩,
      fun i j hpos => ⟨hx.2.2 i j hpos, ?_⟩, fun j => ⟨(hx.2.1 j).le, fun h => ?_⟩,
      fun i => ?_, fun i hi => ?_⟩
    · unfold Instance.effReserve Instance.bid
      rw [hNR.1 j, hNR.2 i j, max_self]
      exact mul_nonneg (by linarith [(hrange i).1]) (hv0 i j)
    · rw [hx.2.1 j] at h; exact absurd h (lt_irrefl 1)
    · have := (hs i).1; unfold P24.surplus at this; linarith
    · have := (hs i).2 hi; unfold P24.surplus at this; linarith
