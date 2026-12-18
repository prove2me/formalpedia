-- Prove2me | solution 2 for ShapleyFair.capped_concave_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:17:40.199886+00:00
-- url     : https://prove2.me/submissions/fc11a731-8731-4175-b530-bd1f1a6e063f

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel
import Theorems.hex_19.hex_2c.Thm_ShapleyFair_lemma_3_5


open Finset

namespace SFAux

/-- rank of `j` among `A` under the arrival order `π`. -/
def rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (A.filter (fun l => π l < π j)).card

lemma rk_swap {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ A) (hj : j ∈ A) :
    rk A ((Equiv.swap i j).trans π) i = rk A π j := by
  unfold rk
  have : A.filter (fun l => π (Equiv.swap i j l) < π j) =
      (A.filter (fun l => π l < π j)).map (Equiv.swap i j).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hl, h⟩
      refine ⟨Equiv.swap i j l, ⟨?_, h⟩, by simp⟩
      rcases eq_or_ne l i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rintro ⟨l', ⟨hl', h⟩, rfl⟩
      refine ⟨?_, by simpa using h⟩
      rcases eq_or_ne l' i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l' j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [this, card_map]

lemma rk_injOn {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (rk A π) A := by
  intro j hj j' hj' h
  by_contra hne
  have key : ∀ a b, a ∈ A → b ∈ A → π a < π b → rk A π a < rk A π b := by
    intro a b ha hb hab
    unfold rk
    apply card_lt_card
    refine ⟨fun l hl => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans hab⟩
    · have := hsub (show a ∈ A.filter (fun l => π l < π b) by simp [ha, hab])
      simp at this
  rcases lt_trichotomy (π j) (π j') with h1 | h1 | h1
  · exact absurd h (key _ _ hj hj' h1).ne
  · exact hne (π.injective h1)
  · exact absurd h.symm (key _ _ hj' hj h1).ne

lemma rk_lt {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) (hj : j ∈ A) :
    rk A π j < A.card := by
  unfold rk
  apply card_lt_card
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have := hsub hj
  simp at this

lemma image_rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    A.image (rk A π) = range A.card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    simp only [mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    simpa using rk_lt A π j hj
  · rw [card_image_of_injOn (rk_injOn A π), card_range]

lemma card_filter_rk_eq_one {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (hr : r < A.card) : (A.filter (fun j => rk A π j = r)).card = 1 := by
  rw [card_eq_one]
  have : r ∈ A.image (rk A π) := by rw [image_rk]; simpa using hr
  simp only [mem_image] at this
  obtain ⟨j, hj, hjr⟩ := this
  refine ⟨j, ?_⟩
  ext l
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hl, hlr⟩
    exact rk_injOn A π hl hj (hlr.trans hjr.symm)
  · rintro rfl; exact ⟨hj, hjr⟩

/-- The key counting lemma: the rank of `i` among `A` is uniform. -/
theorem card_rk_eq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (r : ℕ)
    (hr : r < A.card) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card * A.card =
      n.factorial := by
  have hj : ∀ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card := by
    intro j hjA
    apply card_bij (fun π _ => (Equiv.swap i j).trans π)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      rw [rk_swap A π i j hi hjA, hπ]
    · intro π _ π' _ h
      ext l
      have := congrArg (fun f : Equiv.Perm (Fin n) => f (Equiv.swap i j l)) h
      simp at this; rw [this]
    · intro π hπ
      refine ⟨(Equiv.swap i j).trans π, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        rw [← rk_swap A _ i j hi hjA]
        convert hπ using 2
        ext l; simp
      · ext l; simp
  have hsum : ∑ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      n.factorial := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, card_filter_rk_eq_one A _ r hr]
    simp [Fintype.card_perm]
  rw [sum_congr rfl hj, sum_const, smul_eq_mul] at hsum
  rw [mul_comm]; exact hsum

theorem sum_rk {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (g : ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), g (rk A π i)) * A.card =
      n.factorial * ∑ c ∈ range A.card, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun π => rk A π i) (t := range A.card)
    (fun π _ => by simpa using rk_lt A π i hi)]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_congr rfl (fun π (hπ : π ∈ univ.filter (fun π => rk A π i = c)) => by
    rw [(mem_filter.1 hπ).2]), sum_const, nsmul_eq_mul]
  have h' : ((univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = c)).card : ℝ) * A.card
      = n.factorial := by exact_mod_cast card_rk_eq A i hi c (by simpa using hc)
  linear_combination (g c) * h'

end SFAux

open Finset ShapleyFair

namespace SFAux

/-- the arrival set of `i` in `π`: `i` together with its predecessors. -/
def arr {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  insert i (predecessors π i)

lemma mem_arr_self {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ arr π i :=
  mem_insert_self _ _

lemma arr_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    arr π i = univ.filter (fun j => π j ≤ π i) := by
  ext j
  simp only [arr, predecessors, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | h); exact le_rfl; exact h.le
  · intro h; rcases h.lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl (π.injective h)

lemma arr_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) (hj : j ∈ arr π i) :
    arr ((Equiv.swap i j).trans π) j = arr π i := by
  rw [arr_eq, arr_eq]
  ext x
  simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.swap_apply_right]
  rw [arr_eq] at hj
  simp only [mem_filter, mem_univ, true_and] at hj
  rcases eq_or_ne x i with rfl | h1
  · simp [hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma card_arr {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : (arr π i).card = (π i : ℕ) + 1 := by
  rw [arr_eq]
  have : (univ.filter (fun j => π j ≤ π i)).card = (univ.filter (fun k : Fin n => k ≤ π i)).card := by
    apply card_bij (fun j _ => π j)
    · intro j hj; simpa using hj
    · intro a _ b _ h; exact π.injective h
    · intro k hk; exact ⟨π.symm k, by simpa using hk, by simp⟩
  rw [this, show univ.filter (fun k : Fin n => k ≤ π i) = Iic (π i) by ext; simp, Fin.card_Iic]

/-- fibre counts are symmetric inside the fibre. -/
lemma fibre_swap {n : ℕ} (T : Finset (Fin n)) (i j : Fin n) (hi : i ∈ T) (hj : j ∈ T) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => arr π i = T)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => arr π j = T)).card := by
  apply card_bij (fun π _ => (Equiv.swap i j).trans π)
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    rw [arr_swap π i j (hπ ▸ hj), hπ]
  · intro π _ π' _ h
    ext l
    have := congrArg (fun f : Equiv.Perm (Fin n) => f (Equiv.swap i j l)) h
    simp at this; rw [this]
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    refine ⟨(Equiv.swap i j).trans π, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have h1 : arr ((Equiv.swap j i).trans π) i = arr π j := arr_swap π j i (hπ ▸ hi)
      rw [Equiv.swap_comm] at h1
      rw [h1, hπ]
    · ext l; simp

/-- The exchange identity. -/
theorem exchange {n : ℕ} (G : Finset (Fin n) → Fin n → ℝ) :
    ∑ π : Equiv.Perm (Fin n), ∑ i, G (arr π i) i =
      ∑ π : Equiv.Perm (Fin n), ∑ i, (1 / ((arr π i).card : ℝ)) *
        ∑ j ∈ arr π i, G (arr π i) j := by
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  set N : Fin n → Finset (Fin n) → ℕ :=
    fun i T => (univ.filter (fun π : Equiv.Perm (Fin n) => arr π i = T)).card
  have hfib : ∀ (i : Fin n) (F : Finset (Fin n) → ℝ),
      ∑ π : Equiv.Perm (Fin n), F (arr π i) = ∑ T : Finset (Fin n), (N i T : ℝ) * F T := by
    intro i F
    rw [← Finset.sum_fiberwise univ (fun π : Equiv.Perm (Fin n) => arr π i)]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_congr rfl (fun π (hπ : π ∈ univ.filter (fun π => arr π i = T)) => by
      rw [(mem_filter.1 hπ).2]), sum_const, nsmul_eq_mul]
  rw [sum_congr rfl (fun i _ => hfib i (fun T => G T i)),
    sum_congr rfl (fun i _ => hfib i (fun T => (1 / (T.card : ℝ)) * ∑ j ∈ T, G T j))]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Finset (Fin n))))]
  refine sum_congr rfl fun T _ => ?_
  have hN0 : ∀ i, i ∉ T → N i T = 0 := by
    intro i hi
    simp only [N, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
    intro π h; exact hi (h ▸ mem_arr_self π i)
  rw [← sum_subset (subset_univ T) (fun i _ hi => by rw [hN0 i hi]; simp),
    ← sum_subset (subset_univ T) (fun i _ hi => by rw [hN0 i hi]; simp)]
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hc : (0:ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  calc ∑ i ∈ T, (N i T : ℝ) * G T i
      = ∑ i ∈ T, (1 / (T.card : ℝ)) * ∑ j ∈ T, (N j T : ℝ) * G T j := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
    _ = ∑ i ∈ T, (N i T : ℝ) * ((1 / (T.card : ℝ)) * ∑ j ∈ T, G T j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [show N j T = N i T from fibre_swap T j i hj hi]; ring

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma inCube_iff {m : ℕ} (x : Bundle m) : InCube x ↔ x ∈ bundleCube m := by
  simp only [InCube, bundleCube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩, fun h e => ⟨h.1 e, h.2 e⟩⟩

lemma coalSet_closed {n m : ℕ} (S : Finset (Fin n)) (y : Bundle m) :
    IsClosed {z : Allocation n m | IsCoalitionAllocation S y z} := by
  have h1 : {z : Allocation n m | IsCoalitionAllocation S y z} =
      (⋂ i ∈ S, ⋂ e, ({z : Allocation n m | 0 ≤ z i e} ∩ {z | z i e ≤ 1})) ∩
      (⋂ i ∈ (Sᶜ : Finset (Fin n)), ⋂ e, {z : Allocation n m | z i e = 0}) ∩
      (⋂ e, {z : Allocation n m | ∑ i ∈ S, z i e = y e}) := by
    ext z
    simp only [IsCoalitionAllocation, InCube, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter, mem_compl]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun i hi e => h1 i hi e, fun i hi e => by rw [h2 i hi]; rfl⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i hi e => h1 i hi e, fun i hi => funext fun e => h2 i hi e, h3⟩
  rw [h1]
  have hc : ∀ i e, Continuous fun z : Allocation n m => z i e :=
    fun i e => (continuous_apply e).comp (continuous_apply i)
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_biInter fun i _ => isClosed_iInter fun e =>
      (isClosed_le continuous_const (hc i e)).inter (isClosed_le (hc i e) continuous_const)
  · exact isClosed_biInter fun i _ => isClosed_iInter fun e => isClosed_eq (hc i e) continuous_const
  · exact isClosed_iInter fun e => isClosed_eq (continuous_finsetSum _ fun i _ => hc i e)
      continuous_const

theorem exists_maximizer {n m : ℕ} (I : Instance n m) (hI : IsContinuousInstance I)
    (S : Finset (Fin n)) (hS : S.Nonempty) : ∃ z, IsWelfareMaximizer I S z := by
  set K := {z : Allocation n m | IsCoalitionAllocation S (fullBundle m) z}
  have hKc : IsCompact K := by
    apply IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1))
      (coalSet_closed S _)
    intro z hz
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i e
    by_cases hi : i ∈ S
    · exact hz.1 i hi e
    · rw [hz.2.1 i hi]; simp
  obtain ⟨j, hj⟩ := hS
  have hKn : K.Nonempty := by
    refine ⟨fun i => if i = j then fullBundle m else 0, ?_, ?_, ?_⟩
    · intro i _ e; dsimp only; split_ifs <;> simp [fullBundle]
    · intro i hi; have : i ≠ j := fun h => hi (h ▸ hj)
      simp [this]
    · intro e
      have : ∀ i, (if i = j then fullBundle m else (0 : Bundle m)) e =
          if i = j then fullBundle m e else 0 := fun i => by split_ifs <;> rfl
      dsimp only
      rw [sum_congr rfl (fun i _ => this i), sum_ite_eq' S j, if_pos hj]
  have hcont : ContinuousOn (fun z : Allocation n m => ∑ i ∈ S, I.value i (z i)) K := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hI.2 i).comp (continuous_apply i).continuousOn
      (fun z hz => (inCube_iff _).1 (hz.1 i hi))
  obtain ⟨z, hzK, hzmax⟩ := hKc.exists_isMaxOn hKn hcont
  refine ⟨z, hzK, ?_⟩
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 ⟨j, hj⟩)]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hzK.1, hzK.2.1, hzK.2.2, rfl⟩, ?_⟩
  rintro w ⟨z', h1, h2, h3, rfl⟩
  exact hzmax ⟨h1, h2, h3⟩

theorem exists_selection {n m : ℕ} (I : Instance n m) (hI : IsContinuousInstance I) :
    ∃ X, IsWelfareSelection I X := by
  classical
  refine ⟨fun S => if h : S.Nonempty then (exists_maximizer I hI S h).choose else 0, ?_⟩
  intro S hS
  simp only [dif_pos hS]
  exact (exists_maximizer I hI S hS).choose_spec

lemma concave_cont {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) :
    IsContinuousInstance I := ⟨hI.1, fun i => (hI.2 i).2.2⟩

lemma value_le_full {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) (i : Fin n)
    (x : Bundle m) (hx : InCube x) : I.value i x ≤ I.value i (fullBundle m) := by
  apply (hI.2 i).2.1 ((inCube_iff x).1 hx) ((inCube_iff _).1 (fun e => by simp [fullBundle]))
  intro e; exact (hx e).2

lemma le_coalitionValue {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (S : Finset (Fin n)) (hS : S.Nonempty) (z : Allocation n m)
    (hz : IsCoalitionAllocation S (fullBundle m) z) :
    ∑ i ∈ S, I.value i (z i) ≤ coalitionValue I S := by
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  apply le_csSup
  · refine ⟨∑ i ∈ S, I.value i (fullBundle m), ?_⟩
    rintro w ⟨z', h1, _, _, rfl⟩
    exact sum_le_sum fun i hi => value_le_full I hI i _ (h1 i hi)
  · exact ⟨z, hz.1, hz.2.1, hz.2.2, rfl⟩

/-- Lemma 3.2. -/
theorem lemma32 {n m : ℕ} (I : Instance n m)
    (hI : IsConcaveInstance I) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : Allocation n m) (hz : IsWelfareMaximizer I (insert i S) z) :
    coalitionValue I (insert i S) - coalitionValue I S ≤ I.value i (z i) := by
  rw [← hz.2, sum_insert hi]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [coalitionValue, groupWelfare]
  obtain ⟨j0, hj0⟩ := hS
  have hji : j0 ≠ i := fun h => hi (h ▸ hj0)
  set z' : Allocation n m := fun l => if l = i then 0 else if l = j0 then z j0 + z i else z l
  have hzc := hz.1
  have hnn : ∀ l ∈ insert i S, ∀ e, 0 ≤ z l e := fun l hl e => (hzc.1 l hl e).1
  have hsum : ∀ e, ∑ l ∈ insert i S, z l e = 1 := fun e => hzc.2.2 e
  have hz' : IsCoalitionAllocation S (fullBundle m) z' := by
    refine ⟨fun l hl e => ?_, fun l hl => ?_, fun e => ?_⟩
    · have hli : l ≠ i := fun h => hi (h ▸ hl)
      simp only [z', if_neg hli]
      split_ifs with hl0
      · subst hl0
        have h1 := hnn l (mem_insert_of_mem hl) e
        have h2 := hnn i (mem_insert_self _ _) e
        refine ⟨by simp only [Pi.add_apply]; linarith, ?_⟩
        have : z l e + z i e ≤ ∑ k ∈ insert i S, z k e := by
          rw [sum_insert hi, add_comm]
          have := single_le_sum (fun k hk => hnn k (mem_insert_of_mem hk) e) hl
          linarith
        rw [hsum e] at this; simpa using this
      · exact hzc.1 l (mem_insert_of_mem hl) e
    · simp only [z']
      split_ifs with h1 h2
      · rfl
      · exact absurd (h2 ▸ hj0) hl
      · exact hzc.2.1 l (by simp [h1, hl])
    · have : ∑ l ∈ S, z' l e = ∑ l ∈ S, z l e + z i e := by
        rw [← sum_erase_add S _ hj0, ← sum_erase_add S (fun l => z l e) hj0]
        have : ∑ l ∈ S.erase j0, z' l e = ∑ l ∈ S.erase j0, z l e := by
          refine sum_congr rfl fun l hl => ?_
          have h1 : l ≠ i := fun h => hi (h ▸ mem_of_mem_erase hl)
          have h2 : l ≠ j0 := ne_of_mem_erase hl
          simp [z', h1, h2]
        rw [this]; simp [z', hji]; ring
      rw [this, show (fullBundle m) e = ∑ l ∈ insert i S, z l e from (hsum e).symm, sum_insert hi]
      ring
  have hle := le_coalitionValue I hI S ⟨j0, hj0⟩ z' hz'
  have hmono : ∑ l ∈ S, I.value l (z l) ≤ ∑ l ∈ S, I.value l (z' l) := by
    refine sum_le_sum fun l hl => ?_
    have hli : l ≠ i := fun h => hi (h ▸ hl)
    by_cases hl0 : l = j0
    · subst hl0
      have h1 : z' l = z l + z i := by simp [z', hli]
      rw [h1]
      apply (hI.2 l).2.1 ((inCube_iff _).1 (hzc.1 l (mem_insert_of_mem hl)))
        ((inCube_iff _).1 (by rw [← h1]; exact hz'.1 l hl))
      intro e; simp only [Pi.add_apply]; linarith [hnn i (mem_insert_self _ _) e]
    · simp [z', hli, hl0]
  linarith

/-- Jensen + Lemma 3.2 in the form used for Lemma 3.3 and Section 3.2. -/
theorem shapley_le_avg {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) (i : Fin n)
    (y : Equiv.Perm (Fin n) → Bundle m) (hy : ∀ π, InCube (y π))
    (hmarg : ∀ π, marginalContribution I π i ≤ I.value i (y π)) :
    shapleyValue I i ≤ I.value i (fun e => (∑ π, y π e) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hJ := (hI.2 i).1.le_map_sum (t := univ)
    (w := fun _ => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) (p := y)
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun π _ => (inCube_iff _).1 (hy π))
  have heq : (∑ π, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) • y π) =
      (fun e => (∑ π, y π e) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
    ext e; simp [Finset.sum_apply, div_eq_inv_mul, mul_sum]
  rw [heq] at hJ
  refine le_trans ?_ hJ
  unfold shapleyValue
  rw [div_eq_inv_mul, mul_sum]
  refine sum_le_sum fun π _ => ?_
  simp only [smul_eq_mul, one_div]
  exact mul_le_mul_of_nonneg_left (hmarg π) (by positivity)

theorem temp_inCube {n m : ℕ} (I : Instance n m) (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    InCube (temporaryBundle X π i) :=
  (hX _ (insert_nonempty _ _)).1.1 i (mem_insert_self _ _)

theorem marg_le_temp {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    marginalContribution I π i ≤ I.value i (temporaryBundle X π i) :=
  lemma32 I hI _ i (by simp [predecessors]) (X (insert i (predecessors π i)))
    (hX _ (insert_nonempty _ _))

/-- Lemma 3.3. -/
theorem lemma33 {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ i, shapleyValue I i ≤ I.value i (expectedTemporary X i) := fun i =>
  shapley_le_avg I hI i (fun π => temporaryBundle X π i) (fun π => temp_inCube I X hX π i)
    (fun π => marg_le_temp I hI X hX π i)

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma harm_le2 {n : ℕ} : ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) ≤ Real.log n + 1 := by
  have h := harmonic_le_one_add_log n
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1)) n]
  have : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  linarith

lemma sum_pos_harm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ i, 1 / (((arr π i).card : ℕ) : ℝ) = ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) := by
  simp_rw [card_arr]; push_cast
  exact Equiv.sum_comp π (fun k : Fin n => 1 / ((k.1 : ℝ) + 1))

/-- Lemma 3.4 (exact form): the expected temporary bundles use exactly `H_n` of each item. -/
theorem sum_expected_eq {n m : ℕ} (I : Instance n m)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) (e : Fin m) :
    ∑ i, expectedTemporary X i e = ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) := by
  unfold expectedTemporary
  rw [← sum_div, sum_comm]
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hc.ne']
  have hex := exchange (fun T j => X T j e)
  simp only [temporaryBundle]
  change ∑ π : Equiv.Perm (Fin n), ∑ i, X (arr π i) i e = _
  rw [hex]
  have : ∀ π : Equiv.Perm (Fin n), ∑ i, 1 / ((arr π i).card : ℝ) * ∑ j ∈ arr π i, X (arr π i) j e
      = ∑ i : Fin n, 1 / ((i.1 : ℝ) + 1) := by
    intro π
    rw [← sum_pos_harm π]
    refine sum_congr rfl fun i _ => ?_
    have h := (hX (arr π i) (insert_nonempty _ _)).1.2.2 e
    rw [h]; simp [fullBundle]
  rw [sum_congr rfl (fun π _ => this π), sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem lemma34 {n m : ℕ} (I : Instance n m)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedTemporary X i e ≤ Real.log n + 1 := fun e => by
  rw [sum_expected_eq I X hX e]; exact harm_le2

lemma avg_inCube {n m : ℕ} (y : Equiv.Perm (Fin n) → Bundle m) (hy : ∀ π, InCube (y π)) :
    InCube (fun e => (∑ π, y π e) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  intro e
  refine ⟨div_nonneg (sum_nonneg fun π _ => (hy π e).1) hc.le, ?_⟩
  rw [div_le_one hc]
  calc ∑ π, y π e ≤ ∑ _π : Equiv.Perm (Fin n), (1:ℝ) := sum_le_sum fun π _ => (hy π e).2
    _ = _ := by simp

/-- Scaling step shared by Theorem 3.1 and the capped bound: if bundles `xh i` in the cube use
at most `L ≥ 1` of every item and `ϕ_i ≤ v_i(xh i)`, a feasible `L`-SVF allocation exists. -/
theorem scale_alloc {n m : ℕ} (hn : 0 < n) (I : Instance n m) (hI : IsConcaveInstance I)
    (xh : Allocation n m) (hxh : ∀ i, InCube (xh i)) (L : ℝ) (hL : 1 ≤ L)
    (hsum : ∀ e, ∑ i, xh i e ≤ L) (hφ : ∀ i, shapleyValue I i ≤ I.value i (xh i)) :
    ∃ x : Allocation n m, Feasible x ∧ IsSVF I L x := by
  set i0 : Fin n := ⟨0, hn⟩
  have hL0 : 0 < L := by linarith
  set x : Allocation n m := fun i e => xh i e / L + (if i = i0 then 1 - (∑ j, xh j e) / L else 0)
  have hrest : ∀ e, 0 ≤ 1 - (∑ j, xh j e) / L := fun e => by
    rw [sub_nonneg, div_le_one hL0]; exact hsum e
  have hge : ∀ i e, xh i e / L ≤ x i e := fun i e => by
    simp only [x]; split_ifs <;> linarith [hrest e]
  have hscale_cube : ∀ i, InCube (fun e => xh i e / L) := fun i e =>
    ⟨div_nonneg (hxh i e).1 hL0.le, by rw [div_le_one hL0]; linarith [(hxh i e).2]⟩
  have hxcube : ∀ i, InCube (x i) := by
    intro i e
    refine ⟨le_trans (hscale_cube i e).1 (hge i e), ?_⟩
    simp only [x]
    split_ifs with h
    · subst h
      have : xh i0 e ≤ ∑ j, xh j e := single_le_sum (fun j _ => (hxh j e).1) (mem_univ i0)
      have : xh i0 e / L ≤ (∑ j, xh j e) / L := div_le_div_of_nonneg_right this hL0.le
      linarith
    · linarith [(hscale_cube i e).2]
  refine ⟨x, ⟨hxcube, fun e => ?_⟩, hL, fun i => ?_⟩
  · simp only [x]
    rw [sum_add_distrib, sum_ite_eq' univ i0, if_pos (mem_univ _), ← sum_div]; ring
  · -- concavity scaling then monotonicity
    have hconc := (hI.2 i).1.2 ((inCube_iff _).1 (hxh i)) ((inCube_iff (0 : Bundle m)).1
      (fun e => by simp)) (show (0:ℝ) ≤ 1 / L by positivity)
      (show (0:ℝ) ≤ 1 - 1 / L by rw [sub_nonneg, div_le_one hL0]; exact hL) (by ring)
    have h0 : I.value i 0 = 0 := hI.1.2 i
    have heq : (1 / L) • xh i + (1 - 1 / L) • (0 : Bundle m) = fun e => xh i e / L := by
      ext e; simp [div_eq_inv_mul]
    rw [heq, h0, smul_zero, add_zero, smul_eq_mul] at hconc
    have hmono : I.value i (fun e => xh i e / L) ≤ I.value i (x i) :=
      (hI.2 i).2.1 ((inCube_iff _).1 (hscale_cube i)) ((inCube_iff _).1 (hxcube i))
        (fun e => hge i e)
    calc shapleyValue I i / L ≤ I.value i (xh i) / L :=
          div_le_div_of_nonneg_right (hφ i) hL0.le
      _ = 1 / L * I.value i (xh i) := by ring
      _ ≤ _ := hconc.trans hmono

theorem T31 {n m : ℕ} (hn : 0 < n) (I : Instance n m) (hI : IsConcaveInstance I) :
    ∃ x : Allocation n m, Feasible x ∧ IsSVF I (Real.log n + 1) x := by
  obtain ⟨X, hX⟩ := exists_selection I (concave_cont I hI)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact scale_alloc hn I hI (expectedTemporary X)
    (fun i => avg_inCube _ (fun π => temp_inCube I X hX π i)) _
    (by linarith [Real.log_nonneg hn1]) (lemma34 I X hX) (lemma33 I hI X hX)

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma harm_Ico (a : ℕ) (ha : 1 ≤ a) : ∀ N, a ≤ N →
    ∑ k ∈ Ico a N, 1 / ((k : ℝ) + 1) ≤ Real.log N - Real.log a := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN]
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (N:ℝ) / ((N:ℝ) + 1) by positivity)
    rw [Real.log_div hN0.ne' (by positivity)] at h1
    have h2 : (N:ℝ) / ((N:ℝ) + 1) - 1 = -(1 / ((N:ℝ) + 1)) := by field_simp; ring
    push_cast
    linarith

lemma num_bound (n : ℕ) (A : ℝ) (hA1 : 1 < A) (hAn : A ≤ n) :
    ∑ k ∈ range n, min (1 / ((k : ℝ) + 1)) (A / n) ≤ Real.log A + 2 := by
  have hA0 : 0 < A := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  set T0 := ⌊(n:ℝ) / A⌋₊ with hT0def
  have hq1 : 1 ≤ (n:ℝ) / A := by rw [le_div_iff₀ hA0]; linarith
  have hT1 : 1 ≤ T0 := Nat.le_floor (by simpa using hq1)
  have hTle : (T0 : ℝ) ≤ (n:ℝ) / A := Nat.floor_le (by positivity)
  have hTlt : (n:ℝ) / A < T0 + 1 := Nat.lt_floor_add_one _
  have hTn : T0 ≤ n := by
    have : (T0:ℝ) ≤ n := le_trans hTle (div_le_self hn0.le hA1.le)
    exact_mod_cast this
  rw [← sum_range_add_sum_Ico _ hTn]
  have p1 : ∑ k ∈ range T0, min (1 / ((k : ℝ) + 1)) (A / n) ≤ 1 := by
    calc _ ≤ ∑ k ∈ range T0, A / n := sum_le_sum fun k _ => min_le_right _ _
      _ = T0 * (A / n) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 1 := by
        rw [le_div_iff₀ hA0] at hTle
        rw [mul_div_assoc', div_le_one hn0]; linarith
  have p2 : ∑ k ∈ Ico T0 n, min (1 / ((k : ℝ) + 1)) (A / n) ≤ Real.log n - Real.log T0 :=
    le_trans (sum_le_sum fun k _ => min_le_left _ _) (harm_Ico T0 hT1 n hTn)
  have hT0pos : (0:ℝ) < T0 := by exact_mod_cast hT1
  have p3 : Real.log n - Real.log T0 ≤ Real.log A + 1 := by
    rw [← Real.log_div hn0.ne' hT0pos.ne']
    have hq : (n:ℝ) / T0 ≤ 2 * A := by
      rw [div_le_iff₀ hT0pos]
      rw [div_lt_iff₀ hA0] at hTlt
      have : (1:ℝ) ≤ T0 := by exact_mod_cast hT1
      nlinarith
    have := Real.log_le_log (by positivity) hq
    rw [Real.log_mul (by norm_num) hA0.ne'] at this
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    linarith
  linarith

lemma card_pos_le {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    rk univ π j = (π j : ℕ) := by
  unfold rk
  have : (univ.filter (fun l => π l < π j)).card = (univ.filter (fun k : Fin n => k < π j)).card := by
    apply card_bij (fun l _ => π l)
    · intro l hl; simpa using hl
    · intro a _ b _ h; exact π.injective h
    · intro k hk; exact ⟨π.symm k, by simpa using hk, by simp⟩
  rw [this, show univ.filter (fun k : Fin n => k < π j) = Iio (π j) by ext; simp, Fin.card_Iio]

lemma count_le {n : ℕ} (j : Fin n) (k : ℕ) (hk : k < n) :
    (∑ π : Equiv.Perm (Fin n), if (π j : ℕ) ≤ k then (1:ℝ) else 0) * n =
      n.factorial * (k + 1) := by
  have := sum_rk univ j (mem_univ j) (fun c => if c ≤ k then (1:ℝ) else 0)
  simp only [card_univ, Fintype.card_fin, card_pos_le] at this
  rw [this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : (range n).filter (fun c => c ≤ k) = range (k + 1) := by ext; simp; omega
  rw [this, card_range]; push_cast; ring

/-- Lemma 3.5. -/
theorem lemma35 {n m : ℕ} (hn : 0 < n) (I : Instance n m) (C : CappedData I)
    (hC : DemandsExceedSupply C)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedCappedTemporary C X i e ≤ Real.log (aggregateDemand C e) + 2 := by
  intro e
  set A := aggregateDemand C e with hAdef
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hAn : A ≤ n := by
    calc A = ∑ i, C.demand i e := rfl
      _ ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum fun i _ => C.demand_le_one i e
      _ = n := by simp
  have hc : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hfac : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  refine le_trans ?_ (num_bound n A (hC e) hAn)
  unfold expectedCappedTemporary
  rw [← sum_div, sum_comm, div_le_iff₀ hc]
  simp only [cappedTemporary, temporaryBundle]
  change ∑ π : Equiv.Perm (Fin n), ∑ i, min (X (arr π i) i e) (C.demand i e) ≤ _
  rw [exchange (fun T j => min (X T j e) (C.demand j e))]
  set pre : Equiv.Perm (Fin n) → ℕ → Finset (Fin n) :=
    fun π k => univ.filter (fun j => (π j : ℕ) ≤ k)
  have hstep : ∀ π : Equiv.Perm (Fin n),
      ∑ i, 1 / ((arr π i).card : ℝ) * ∑ j ∈ arr π i, min (X (arr π i) j e) (C.demand j e) ≤
      ∑ k ∈ range n, 1 / ((k:ℝ) + 1) * min 1 (∑ j ∈ pre π k, C.demand j e) := by
    intro π
    have h1 : ∀ i, ∑ j ∈ arr π i, min (X (arr π i) j e) (C.demand j e) ≤
        min 1 (∑ j ∈ pre π (π i), C.demand j e) := by
      intro i
      have hpre : arr π i = pre π (π i) := by
        rw [arr_eq]; ext j; simp only [pre, mem_filter, mem_univ, true_and]
        exact Iff.rfl
      have hsum1 := (hX (arr π i) (insert_nonempty _ _)).1.2.2 e
      apply le_min
      · calc _ ≤ ∑ j ∈ arr π i, X (arr π i) j e := sum_le_sum fun j _ => min_le_left _ _
          _ = 1 := by rw [hsum1]; rfl
      · rw [← hpre]; exact sum_le_sum fun j _ => min_le_right _ _
    calc _ ≤ ∑ i, 1 / (((π i : ℕ) : ℝ) + 1) * min 1 (∑ j ∈ pre π (π i), C.demand j e) := by
          refine sum_le_sum fun i _ => ?_
          rw [card_arr]; push_cast
          exact mul_le_mul_of_nonneg_left (h1 i) (by positivity)
      _ = ∑ k : Fin n, 1 / (((k : ℕ) : ℝ) + 1) * min 1 (∑ j ∈ pre π k, C.demand j e) :=
          Equiv.sum_comp π (fun k : Fin n => 1 / (((k : ℕ) : ℝ) + 1) *
            min 1 (∑ j ∈ pre π k, C.demand j e))
      _ = _ := Fin.sum_univ_eq_sum_range (fun k => 1 / ((k:ℝ) + 1) *
            min 1 (∑ j ∈ pre π k, C.demand j e)) n
  refine le_trans (sum_le_sum fun π _ => hstep π) ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hkn : k < n := mem_range.1 hk
  rw [← mul_sum]
  have hpreSum : ∑ π : Equiv.Perm (Fin n), ∑ j ∈ pre π k, C.demand j e =
      n.factorial * (k + 1) / n * A := by
    have hj : ∀ j, (∑ π : Equiv.Perm (Fin n), if (π j : ℕ) ≤ k then C.demand j e else 0) =
        n.factorial * (k + 1) / n * C.demand j e := by
      intro j
      have h1 : (∑ π : Equiv.Perm (Fin n), if (π j : ℕ) ≤ k then (1:ℝ) else 0) =
          n.factorial * (k+1) / n := by
        rw [eq_div_iff hnR.ne']; exact count_le j k hkn
      rw [← h1, sum_mul]; refine sum_congr rfl fun π _ => ?_; split_ifs <;> simp
    simp only [pre]
    simp_rw [sum_filter]
    rw [sum_comm, sum_congr rfl (fun j _ => hj j), ← mul_sum]; rfl
  have hmin : ∑ π : Equiv.Perm (Fin n), min 1 (∑ j ∈ pre π k, C.demand j e) ≤
      n.factorial * min (1 / ((k:ℝ) + 1)) (A / n) * ((k:ℝ) + 1) := by
    have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rcases le_total (1 / ((k:ℝ) + 1)) (A / n) with h | h
    · rw [min_eq_left h]
      calc _ ≤ ∑ _π : Equiv.Perm (Fin n), (1:ℝ) := sum_le_sum fun π _ => min_le_left _ _
        _ = n.factorial := by simp [Fintype.card_perm]
        _ = _ := by field_simp
    · rw [min_eq_right h]
      calc _ ≤ ∑ π : Equiv.Perm (Fin n), ∑ j ∈ pre π k, C.demand j e :=
            sum_le_sum fun π _ => min_le_right _ _
        _ = _ := by rw [hpreSum]; ring
  calc 1 / ((k:ℝ) + 1) * ∑ π : Equiv.Perm (Fin n), min 1 (∑ j ∈ pre π k, C.demand j e)
      ≤ 1 / ((k:ℝ) + 1) * (n.factorial * min (1 / ((k:ℝ) + 1)) (A / n) * ((k:ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = min (1 / ((k:ℝ) + 1)) (A / n) * Fintype.card (Equiv.Perm (Fin n)) := by
        rw [hfac]; field_simp

end SFAux

namespace SFAux

theorem capped_upper {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (I : Instance n m) (hI : IsConcaveInstance I) (C : CappedData I)
    (hC : DemandsExceedSupply C)
    (h35 : ∀ X : Finset (Fin n) → Allocation n m, IsWelfareSelection I X →
      ∀ e, ∑ i, expectedCappedTemporary C X i e ≤ Real.log (aggregateDemand C e) + 2) :
    ∃ x : Allocation n m, Feasible x ∧
      IsSVF I (Real.log (maxAggregateDemand C) + 2) x := by
  obtain ⟨X, hX⟩ := exists_selection I (concave_cont I hI)
  have hbdd : BddAbove (Set.range (aggregateDemand C)) := (Set.finite_range _).bddAbove
  have hle : ∀ e, aggregateDemand C e ≤ maxAggregateDemand C :=
    fun e => le_csSup hbdd ⟨e, rfl⟩
  have hD1 : 1 < maxAggregateDemand C := lt_of_lt_of_le (hC ⟨0, hm⟩) (hle _)
  have hcube : ∀ π i, InCube (cappedTemporary C X π i) := by
    intro π i e
    have h := temp_inCube I X hX π i e
    exact ⟨le_min h.1 (C.demand_pos i e).le, le_trans (min_le_left _ _) h.2⟩
  refine scale_alloc hn I hI (expectedCappedTemporary C X)
    (fun i => avg_inCube _ (fun π => hcube π i)) _
    (by linarith [Real.log_pos hD1]) (fun e => ?_) (fun i => ?_)
  · refine le_trans (h35 X hX e) ?_
    have := Real.log_le_log (lt_trans one_pos (hC e)) (hle e)
    linarith
  · exact shapley_le_avg I hI i (fun π => cappedTemporary C X π i) (fun π => hcube π i)
      (fun π => by
        rw [show I.value i (cappedTemporary C X π i) = I.value i (temporaryBundle X π i) from
          (C.capped i _ (temp_inCube I X hX π i)).symm]
        exact marg_le_temp I hI X hX π i)

end SFAux

open ShapleyFair in
theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (I : Instance n m) (hI : IsConcaveInstance I) (C : CappedData I)
    (hC : DemandsExceedSupply C) :
    ∃ x : Allocation n m, Feasible x ∧
      IsSVF I (Real.log (maxAggregateDemand C) + 2) x :=
  SFAux.capped_upper hn hm I hI C hC (fun X hX => lemma_3_5 hn hm I hI C hC X hX)
