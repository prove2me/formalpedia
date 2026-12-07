-- Prove2me | solution 1 for StretchDepth.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:17.480298+00:00
-- url     : https://prove2.me/submissions/46b6e776-2d37-47a2-ba0d-cfa408b71af5

import Definitions.hex_3b.hex_e8.Def_StretchDepth_IsConstruction
import Definitions.hex_5d.hex_f9.Def_StretchDepth_IsPRGReduction
import Definitions.hex_18.hex_61.Def_StretchDepth_Qset
import Definitions.hex_28.hex_ea.Def_StretchDepth_Supplement_IsPRFConstruction
import Definitions.hex_74.hex_4a.Def_StretchDepth_crit
import Definitions.hex_04.hex_27.Def_StretchDepth_testOf
import Mathlib




set_option autoImplicit false

namespace CQ
open StretchDepth

/-- Weight of one coordinate value. -/
noncomputable def wt (N : ℕ) (p : ℝ) (u : Option (Bits N)) : ℝ :=
  if u = none then p else (1 - p) / 2 ^ N

theorem rw_eq {n N : ℕ} (p : ℝ) (ρ : PartialAssign n N) :
    restrWeight p ρ = ∏ w : Bits n, wt N p (ρ w) := rfl

theorem wt_nonneg (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Option (Bits N)) :
    0 ≤ wt N p u := by
  unfold wt; split_ifs
  · exact hp0
  · have : 0 ≤ 1 - p := by linarith
    positivity

theorem rw_nonneg {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : PartialAssign n N) :
    0 ≤ restrWeight p ρ := by
  rw [rw_eq]; exact Finset.prod_nonneg fun w _ => wt_nonneg N p hp0 hp1 _

theorem wt_sum (N : ℕ) (p : ℝ) : ∑ u : Option (Bits N), wt N p u = 1 := by
  rw [Fintype.sum_option]
  simp only [wt, if_true, reduceCtorEq, if_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
  rw [this]; field_simp; ring

theorem rw_update {n N : ℕ} (p : ℝ) (ρ : PartialAssign n N) (w : Bits n) (u : Option (Bits N)) :
    restrWeight p (Function.update ρ w u) * wt N p (ρ w) = restrWeight p ρ * wt N p u := by
  rw [rw_eq, rw_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
  have : ∏ x ∈ Finset.univ.erase w, wt N p (Function.update ρ w u x) =
      ∏ x ∈ Finset.univ.erase w, wt N p (ρ x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring

theorem swap_update {n N : ℕ} (w : Bits n) (f : PartialAssign n N → Option (Bits N) → ℝ) :
    ∑ ρ : PartialAssign n N, ∑ u : Option (Bits N), f (Function.update ρ w u) (ρ w) =
      ∑ ρ : PartialAssign n N, ∑ u : Option (Bits N), f ρ u := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (PartialAssign n N) × Option (Bits N) ≃ (PartialAssign n N) × Option (Bits N) :=
    { toFun := fun p => (Function.update p.1 w p.2, p.1 w)
      invFun := fun p => (Function.update p.1 w p.2, p.1 w)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => by simp [e])

/-- One-coordinate Fubini. -/
theorem coord {n N : ℕ} (p : ℝ) (w : Bits n) (A : Option (Bits N) → ℝ)
    (B : PartialAssign n N → ℝ) (hB : ∀ ρ u, B (Function.update ρ w u) = B ρ) :
    ∑ ρ : PartialAssign n N, restrWeight p ρ * (A (ρ w) * B ρ) =
      (∑ u : Option (Bits N), wt N p u * A u) * ∑ ρ : PartialAssign n N, restrWeight p ρ * B ρ := by
  have h1 : ∑ ρ : PartialAssign n N, restrWeight p ρ * (A (ρ w) * B ρ) =
      ∑ ρ : PartialAssign n N, ∑ u : Option (Bits N),
        (fun ρ' u' => wt N p u' * A u' * (restrWeight p ρ' * B ρ')) (Function.update ρ w u) (ρ w) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [hB]
    have : ∀ u, wt N p (ρ w) * A (ρ w) * (restrWeight p (Function.update ρ w u) * B ρ) =
        restrWeight p ρ * (A (ρ w) * B ρ) * wt N p u := by
      intro u
      have := rw_update p ρ w u
      linear_combination A (ρ w) * B ρ * this
    simp only [this]
    rw [← Finset.mul_sum, wt_sum, mul_one]
  rw [h1, swap_update w (fun ρ' u' => wt N p u' * A u' * (restrWeight p ρ' * B ρ')),
    Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]

/-- Multi-coordinate Fubini. -/
theorem prod_coord {n N : ℕ} (p : ℝ) (W : Finset (Bits n)) (A : Bits n → Option (Bits N) → ℝ)
    (B : PartialAssign n N → ℝ) (hB : ∀ w ∈ W, ∀ ρ u, B (Function.update ρ w u) = B ρ) :
    ∑ ρ : PartialAssign n N, restrWeight p ρ * ((∏ w ∈ W, A w (ρ w)) * B ρ) =
      (∏ w ∈ W, ∑ u : Option (Bits N), wt N p u * A w u) *
        ∑ ρ : PartialAssign n N, restrWeight p ρ * B ρ := by
  classical
  induction W using Finset.induction_on generalizing B with
  | empty => simp
  | insert w0 W' hw0 ih =>
    have e : ∀ ρ : PartialAssign n N, (∏ w ∈ insert w0 W', A w (ρ w)) * B ρ =
        A w0 (ρ w0) * ((∏ w ∈ W', A w (ρ w)) * B ρ) := by
      intro ρ; rw [Finset.prod_insert hw0]; ring
    simp only [e]
    rw [coord p w0 (A w0) (fun ρ => (∏ w ∈ W', A w (ρ w)) * B ρ), ih B, Finset.prod_insert hw0]
    · ring
    · intro w hw ρ u; exact hB w (Finset.mem_insert_of_mem hw) ρ u
    · intro ρ u
      rw [hB w0 (Finset.mem_insert_self _ _)]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [Function.update_of_ne]
      rintro rfl; exact hw0 hw

theorem rw_sum {n N : ℕ} (p : ℝ) : ∑ ρ : PartialAssign n N, restrWeight p ρ = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Bits n => (Finset.univ : Finset (Option (Bits N))))
    (fun _ u => wt N p u)
  simp only [wt_sum, Finset.prod_const_one, Fintype.piFinset_univ] at h
  rw [h]; rfl

theorem queriesOf_congr {n N M : ℕ} (G1 G2 : Bits n → Bits N) (t : RoundTree n N M)
    (h : ∀ w ∈ (queriesOf G1 t).flatten, G1 w = G2 w) : queriesOf G2 t = queriesOf G1 t := by
  induction t with
  | output y => rfl
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append] at h ⊢
    have e : (fun i => G2 (ws.get i)) = fun i => G1 (ws.get i) := by
      funext i; exact (h _ (Or.inl (List.get_mem ws i))).symm
    rw [e]
    congr 1
    exact ih _ fun w hw => h w (Or.inr hw)

theorem crit_output {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N) (y : Bits M)
    (j : ℕ) : crit ρ G (.output y : RoundTree n N M) j = 0 := by
  simp [crit, queriesOf]

theorem crit_zero {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N)
    (t : RoundTree n N M) : crit ρ G t 0 = 0 := by
  simp [crit]

theorem crit_round_succ {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N)
    (ws : List (Bits n)) (k : (Fin ws.length → Bits N) → RoundTree n N M) (j : ℕ) :
    crit ρ G (.round ws k) (j + 1) =
      (ws.filter fun w => ρ w = none).length + crit ρ G (k fun i => G (ws.get i)) j := by
  simp [crit, queriesOf, List.take_succ_cons, List.flatten_cons, List.filter_append]

/-- The oracle `G` with the answers on `ws` overridden by `c`. -/
noncomputable def ov {n N : ℕ} (G : Bits n → Bits N) (ws : List (Bits n))
    (c : Fin ws.length → Bits N) : Bits n → Bits N :=
  fun w => if h : w ∈ ws then c ⟨ws.idxOf w, List.idxOf_lt_length_of_mem h⟩ else G w

theorem ov_get {n N : ℕ} (G : Bits n → Bits N) (ws : List (Bits n)) (hnd : ws.Nodup)
    (c : Fin ws.length → Bits N) : (fun i => ov G ws c (ws.get i)) = c := by
  funext i
  have hm : ws.get i ∈ ws := List.get_mem ws i
  simp only [ov, dif_pos hm]
  congr 1
  exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)

/-- Facts about the subtree `k c` of a no-repeat tree. -/
theorem sub_facts {n N M : ℕ} (ws : List (Bits n)) (k : (Fin ws.length → Bits N) → RoundTree n N M)
    (q' : ℕ) (hq : ∀ G : Bits n → Bits N, numQueries G (.round ws k) ≤ q')
    (hnd : ∀ G : Bits n → Bits N, (queriesOf G (.round ws k)).flatten.Nodup)
    (c : Fin ws.length → Bits N) (G : Bits n → Bits N) :
    ws.Nodup ∧ numQueries G (k c) + ws.length ≤ q' ∧ (queriesOf G (k c)).flatten.Nodup ∧
      ∀ w ∈ ws, w ∉ (queriesOf G (k c)).flatten := by
  have hws : ws.Nodup := by
    have := hnd G
    simp only [queriesOf, List.flatten_cons] at this
    exact this.of_append_left
  have h1 := hnd (ov G ws c)
  have h2 := hq (ov G ws c)
  simp only [queriesOf, numQueries, List.flatten_cons, ov_get G ws hws c, List.length_append]
    at h1 h2
  have hdis : ∀ w ∈ ws, w ∉ (queriesOf (ov G ws c) (k c)).flatten := fun w hw hw' =>
    (List.nodup_append.1 h1).2.2 w hw w hw' rfl
  have heq : queriesOf G (k c) = queriesOf (ov G ws c) (k c) := by
    refine queriesOf_congr _ _ _ fun w hw => ?_
    have : w ∉ ws := fun h => hdis w h hw
    simp [ov, this]
  refine ⟨hws, ?_, ?_, ?_⟩
  · unfold numQueries; rw [heq]; omega
  · rw [heq]; exact h1.of_append_right
  · rw [heq]; exact hdis

/-- The event of the Critical Query bound, with `j` standing for `j - 1`. -/
def Ev {n N M : ℕ} (t : RoundTree n N M) (j a b : ℕ) (ρ : PartialAssign n N) : Prop :=
  ∃ G : Bits n → Bits N, Extends G ρ ∧ crit ρ G t j = a ∧ crit ρ G t (j + 1) = b

theorem mem_take_flatten {α : Type*} (l : List (List α)) (i : ℕ) (x : α)
    (h : x ∈ (l.take i).flatten) : x ∈ l.flatten := by
  rw [List.mem_flatten] at h ⊢
  obtain ⟨l', hl', hx⟩ := h
  exact ⟨l', List.mem_of_mem_take hl', hx⟩

theorem inv1 {n N M : ℕ} (t : RoundTree n N M) (w : Bits n)
    (hav : ∀ G : Bits n → Bits N, w ∉ (queriesOf G t).flatten) (j a b : ℕ)
    (ρ : PartialAssign n N) (u : Option (Bits N)) (h : Ev t j a b ρ) :
    Ev t j a b (Function.update ρ w u) := by
  obtain ⟨G, hG, h1, h2⟩ := h
  have hq : queriesOf (Function.update G w (u.getD (G w))) t = queriesOf G t := by
    refine queriesOf_congr _ _ _ fun w' hw' => ?_
    have : w' ≠ w := by rintro rfl; exact hav G hw'
    rw [Function.update_of_ne this]
  have hc : ∀ i, crit (Function.update ρ w u) (Function.update G w (u.getD (G w))) t i =
      crit ρ G t i := by
    intro i
    unfold crit
    rw [hq]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have : x ≠ w := by rintro rfl; exact hav G (mem_take_flatten _ _ _ hx)
    rw [Function.update_of_ne this]
  refine ⟨Function.update G w (u.getD (G w)), ?_, by rw [hc, h1], by rw [hc, h2]⟩
  intro w' z hz
  by_cases hw : w' = w
  · subst hw
    rw [Function.update_self] at hz ⊢
    rw [hz]; rfl
  · rw [Function.update_of_ne hw] at hz ⊢
    exact hG w' z hz

theorem inv {n N M : ℕ} (t : RoundTree n N M) (w : Bits n)
    (hav : ∀ G : Bits n → Bits N, w ∉ (queriesOf G t).flatten) (j a b : ℕ)
    (ρ : PartialAssign n N) (u : Option (Bits N)) :
    Ev t j a b (Function.update ρ w u) ↔ Ev t j a b ρ := by
  refine ⟨fun h => ?_, inv1 t w hav j a b ρ u⟩
  have := inv1 t w hav j a b _ (ρ w) h
  rwa [Function.update_idem, Function.update_eq_self] at this

open Classical in
/-- Indicator. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_true {P : Prop} (h : P) : ind P = 1 := by unfold ind; rw [if_pos h]
theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by unfold ind; rw [if_neg h]

theorem exp_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : PartialAssign n N → ℝ)
    (h : ∀ ρ, f ρ ≤ g ρ) : expRho p f ≤ expRho p g :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (rw_nonneg p hp0 hp1 ρ)

theorem exp_const {n N : ℕ} (p : ℝ) (c : ℝ) : expRho p (fun _ : PartialAssign n N => c) = c := by
  unfold expRho; rw [← Finset.sum_mul, rw_sum, one_mul]

theorem exp_sum {n N : ℕ} {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → PartialAssign n N → ℝ) :
    expRho p (fun ρ => ∑ i ∈ s, f i ρ) = ∑ i ∈ s, expRho p (f i) := by
  unfold expRho
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem wt_none (N : ℕ) (p : ℝ) : ∑ u : Option (Bits N), wt N p u * ind (u = none) = p := by
  rw [Fintype.sum_option]
  simp [wt, ind]

theorem wt_some (N : ℕ) (p : ℝ) (z : Bits N) :
    ∑ u : Option (Bits N), wt N p u * ind (u = some z) = (1 - p) / 2 ^ N := by
  rw [Fintype.sum_option]
  simp [wt, ind]

theorem ext_exists {n N : ℕ} (ρ : PartialAssign n N) : ∃ G : Bits n → Bits N, Extends G ρ :=
  ⟨fun w => (ρ w).getD default, fun w z h => by simp [h]⟩

theorem vdm {α : Type*} [DecidableEq α] (W : Finset α) (n' b : ℕ) :
    ∑ F ∈ W.powerset, (if F.card ≤ b then n'.choose (b - F.card) else 0) ≤
      (W.card + n').choose b := by
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ b then n'.choose (b - m) else 0),
    Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => W.card.choose i * n'.choose j)]
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset ?_
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
  omega

theorem term_bound (T p C : ℝ) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (L a b f : ℕ) (hL : f ≤ L) (ha : f ≤ a) (hb : f ≤ b) :
    T ^ L * (p ^ f * ((1 - p) / T) ^ (L - f) * (T ^ (a - f) * C * p ^ (b - f))) ≤
      T ^ a * C * p ^ b := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [Nat.add_sub_cancel_left]
  have h1 : (1 - p) ^ l' ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have e : T ^ (f + l') * (p ^ f * ((1 - p) / T) ^ l' * (T ^ a' * C * p ^ b')) =
      (T ^ (f + a') * C * p ^ (f + b')) * (1 - p) ^ l' := by
    rw [div_pow]; field_simp; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) h1

theorem card_ans (N L : ℕ) : ((Fintype.card (Fin L → Bits N) : ℕ) : ℝ) = ((2 : ℝ) ^ N) ^ L := by
  simp [Bits]

noncomputable def cExt {n N : ℕ} (ws : List (Bits n)) (c : Fin ws.length → Bits N) : ℕ → Bits N :=
  fun i => if h : i < ws.length then c ⟨i, h⟩ else default

noncomputable def Afun {n N : ℕ} (ws : List (Bits n)) (F : Finset (Bits n))
    (c : Fin ws.length → Bits N) (w : Bits n) (u : Option (Bits N)) : ℝ :=
  if w ∈ F then ind (u = none) else ind (u = some (cExt ws c (ws.idxOf w)))

noncomputable def Bfun {n N M : ℕ} (ws : List (Bits n))
    (k : (Fin ws.length → Bits N) → RoundTree n N M) (j a b : ℕ) (F : Finset (Bits n))
    (c : Fin ws.length → Bits N) (ρ : PartialAssign n N) : ℝ :=
  ind (F.card ≤ a ∧ F.card ≤ b ∧ Ev (k c) j (a - F.card) (b - F.card) ρ)

theorem round_succ {n N M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ws : List (Bits n))
    (k : (Fin ws.length → Bits N) → RoundTree n N M) (q' : ℕ)
    (hq : ∀ G : Bits n → Bits N, numQueries G (.round ws k) ≤ q')
    (hnd : ∀ G : Bits n → Bits N, (queriesOf G (.round ws k)).flatten.Nodup) (j a b : ℕ)
    (ih : ∀ (c : Fin ws.length → Bits N) (a' b' : ℕ),
      expRho p (fun ρ => ind (Ev (k c) j a' b' ρ)) ≤
        ((2 : ℝ) ^ N) ^ a' * ((q' - ws.length).choose b' : ℝ) * p ^ b') :
    expRho p (fun ρ => ind (Ev (.round ws k) (j + 1) a b ρ)) ≤
      ((2 : ℝ) ^ N) ^ a * (q'.choose b : ℝ) * p ^ b := by
  classical
  have hsf := fun c => sub_facts ws k q' hq hnd c (fun _ => default)
  have hws : ws.Nodup := by
    have := hnd (fun _ => default)
    simp only [queriesOf, List.flatten_cons] at this
    exact this.of_append_left
  have hLq : ws.length ≤ q' := by
    have := hq (fun _ => default)
    simp only [queriesOf, numQueries, List.flatten_cons, List.length_append] at this
    omega
  have hcard : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup hws
  have hA0 : ∀ (F : Finset (Bits n)) (c : Fin ws.length → Bits N) (w : Bits n)
      (u : Option (Bits N)), 0 ≤ Afun ws F c w u := by
    intro F c w u; simp only [Afun]; split_ifs <;> exact ind_nonneg _
  have hterm0 : ∀ (F : Finset (Bits n)) (c : Fin ws.length → Bits N) (ρ : PartialAssign n N),
      0 ≤ (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ := fun F c ρ =>
    mul_nonneg (Finset.prod_nonneg fun w _ => hA0 F c w _) (ind_nonneg _)
  -- cover
  have hcover : ∀ ρ : PartialAssign n N, ind (Ev (.round ws k) (j + 1) a b ρ) ≤
      ∑ F ∈ ws.toFinset.powerset, ∑ c : Fin ws.length → Bits N,
        (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ := by
    intro ρ
    by_cases h : Ev (.round ws k) (j + 1) a b ρ
    · obtain ⟨G, hG, h1, h2⟩ := h
      rw [crit_round_succ] at h1 h2
      set F0 := ws.toFinset.filter (fun w => ρ w = none) with hF0
      have hF0c : F0.card = (ws.filter fun w => ρ w = none).length := by
        rw [← List.toFinset_card_of_nodup (hws.filter _)]
        congr 1
        ext w
        simp [hF0]
      have hone : (∏ w ∈ ws.toFinset, Afun ws F0 (fun i => G (ws.get i)) w (ρ w)) *
          Bfun ws k j a b F0 (fun i => G (ws.get i)) ρ = 1 := by
        have hB1 : Bfun ws k j a b F0 (fun i => G (ws.get i)) ρ = 1 := by
          simp only [Bfun]
          exact ind_true ⟨by omega, by omega, G, hG, by omega, by omega⟩
        have hA1 : ∀ w ∈ ws.toFinset, Afun ws F0 (fun i => G (ws.get i)) w (ρ w) = 1 := by
          intro w hw
          have hwm : w ∈ ws := List.mem_toFinset.1 hw
          simp only [Afun]
          split_ifs with hwF
          · exact ind_true (Finset.mem_filter.1 hwF).2
          · have hne : ρ w ≠ none := fun hn => hwF (Finset.mem_filter.2 ⟨hw, hn⟩)
            obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
            refine ind_true ?_
            rw [hz]
            congr 1
            simp only [cExt, dif_pos (List.idxOf_lt_length_of_mem hwm)]
            rw [← hG w z hz]
            congr 1
            exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hwm)).symm
        rw [Finset.prod_eq_one hA1, hB1, mul_one]
      rw [ind_true ⟨G, hG, by rw [crit_round_succ]; exact h1, by rw [crit_round_succ]; exact h2⟩]
      have hF0m : F0 ∈ ws.toFinset.powerset :=
        Finset.mem_powerset.2 (Finset.filter_subset _ _)
      calc (1 : ℝ) = (∏ w ∈ ws.toFinset, Afun ws F0 (fun i => G (ws.get i)) w (ρ w)) *
            Bfun ws k j a b F0 (fun i => G (ws.get i)) ρ := hone.symm
        _ ≤ ∑ c : Fin ws.length → Bits N, (∏ w ∈ ws.toFinset, Afun ws F0 c w (ρ w)) * Bfun ws k j a b F0 c ρ :=
            Finset.single_le_sum (f := fun c => (∏ w ∈ ws.toFinset, Afun ws F0 c w (ρ w)) * Bfun ws k j a b F0 c ρ)
              (fun c _ => hterm0 F0 c ρ) (Finset.mem_univ _)
        _ ≤ _ := Finset.single_le_sum
            (f := fun F => ∑ c : Fin ws.length → Bits N,
              (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ)
            (fun F _ => Finset.sum_nonneg fun c _ => hterm0 F c ρ) hF0m
    · rw [ind_false h]
      exact Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun c _ => hterm0 F c ρ
  -- per-term expectation
  have hEterm : ∀ F ∈ ws.toFinset.powerset, ∀ c : Fin ws.length → Bits N,
      expRho p (fun ρ => (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ) ≤
        p ^ F.card * ((1 - p) / 2 ^ N) ^ (ws.length - F.card) *
          (if F.card ≤ a ∧ F.card ≤ b then
            ((2 : ℝ) ^ N) ^ (a - F.card) * ((q' - ws.length).choose (b - F.card) : ℝ) *
              p ^ (b - F.card) else 0) := by
    intro F hF c
    have hFW : F ⊆ ws.toFinset := Finset.mem_powerset.1 hF
    have hBinv : ∀ w ∈ ws.toFinset, ∀ (ρ : PartialAssign n N) (u : Option (Bits N)),
        Bfun ws k j a b F c (Function.update ρ w u) = Bfun ws k j a b F c ρ := by
      intro w hw ρ u
      simp only [Bfun]
      have := inv (k c) w (fun G => (sub_facts ws k q' hq hnd c G).2.2.2 w
        (List.mem_toFinset.1 hw)) j (a - F.card) (b - F.card) ρ u
      rw [this]
    have h1 := prod_coord p ws.toFinset (Afun ws F c) (Bfun ws k j a b F c) hBinv
    have hprod : ∏ w ∈ ws.toFinset, ∑ u : Option (Bits N), wt N p u * Afun ws F c w u =
        p ^ F.card * ((1 - p) / 2 ^ N) ^ (ws.length - F.card) := by
      have : ∀ w ∈ ws.toFinset, ∑ u : Option (Bits N), wt N p u * Afun ws F c w u =
          if w ∈ F then p else (1 - p) / 2 ^ N := by
        intro w _
        simp only [Afun]
        split_ifs
        · exact wt_none N p
        · exact wt_some N p _
      rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hFW, Finset.filter_not,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hFW, Finset.card_sdiff_of_subset hFW,
        hcard]
    unfold expRho
    rw [h1, hprod]
    refine mul_le_mul_of_nonneg_left ?_ (by
      have : 0 ≤ 1 - p := by linarith
      positivity)
    split_ifs with hcond
    · refine le_trans (exp_mono p hp0 hp1 _ _ fun ρ => ?_) (ih c (a - F.card) (b - F.card))
      simp only [Bfun]
      by_cases hE : Ev (k c) j (a - F.card) (b - F.card) ρ
      · rw [ind_true hE]; exact ind_le_one _
      · rw [ind_false hE, ind_false (fun h => hE h.2.2)]
    · have : ∀ ρ : PartialAssign n N, Bfun ws k j a b F c ρ = 0 := fun ρ =>
        ind_false fun h => hcond ⟨h.1, h.2.1⟩
      simp only [this, mul_zero, Finset.sum_const_zero, le_refl]
  -- assemble
  have hT : (0 : ℝ) < 2 ^ N := by positivity
  calc expRho p (fun ρ => ind (Ev (.round ws k) (j + 1) a b ρ))
      ≤ expRho p (fun ρ => ∑ F ∈ ws.toFinset.powerset, ∑ c : Fin ws.length → Bits N,
          (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ) := exp_mono p hp0 hp1 _ _ hcover
    _ = ∑ F ∈ ws.toFinset.powerset, ∑ c : Fin ws.length → Bits N,
          expRho p (fun ρ => (∏ w ∈ ws.toFinset, Afun ws F c w (ρ w)) * Bfun ws k j a b F c ρ) := by
        rw [exp_sum]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [exp_sum]
    _ ≤ ∑ F ∈ ws.toFinset.powerset, ((2 : ℝ) ^ N) ^ a * p ^ b *
          ((if F.card ≤ b then (q' - ws.length).choose (b - F.card) else 0 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun F hF => ?_
        have hFL : F.card ≤ ws.length := by
          rw [← hcard]; exact Finset.card_le_card (Finset.mem_powerset.1 hF)
        refine le_trans (Finset.sum_le_sum fun c _ => hEterm F hF c) ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_ans]
        by_cases hcond : F.card ≤ a ∧ F.card ≤ b
        · rw [if_pos hcond, if_pos hcond.2]
          have := term_bound ((2 : ℝ) ^ N) p ((q' - ws.length).choose (b - F.card) : ℝ) hT hp0 hp1
            (by positivity) ws.length a b F.card hFL hcond.1 hcond.2
          linarith
        · rw [if_neg hcond, mul_zero, mul_zero]
          positivity
    _ = ((2 : ℝ) ^ N) ^ a * p ^ b * ((∑ F ∈ ws.toFinset.powerset,
          (if F.card ≤ b then (q' - ws.length).choose (b - F.card) else 0) : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ ≤ ((2 : ℝ) ^ N) ^ a * p ^ b * (q'.choose b : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := vdm ws.toFinset (q' - ws.length) b
        rw [hcard, Nat.add_sub_cancel' hLq] at this
        exact_mod_cast this
    _ = ((2 : ℝ) ^ N) ^ a * (q'.choose b : ℝ) * p ^ b := by ring

theorem round_zero {n N M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ws : List (Bits n))
    (k : (Fin ws.length → Bits N) → RoundTree n N M) (q' : ℕ)
    (hq : ∀ G : Bits n → Bits N, numQueries G (.round ws k) ≤ q')
    (hnd : ∀ G : Bits n → Bits N, (queriesOf G (.round ws k)).flatten.Nodup) (a b : ℕ) :
    expRho p (fun ρ => ind (Ev (.round ws k) 0 a b ρ)) ≤
      ((2 : ℝ) ^ N) ^ a * (q'.choose b : ℝ) * p ^ b := by
  classical
  have hws : ws.Nodup := by
    have := hnd (fun _ => default)
    simp only [queriesOf, List.flatten_cons] at this
    exact this.of_append_left
  have hLq : ws.length ≤ q' := by
    have := hq (fun _ => default)
    simp only [queriesOf, numQueries, List.flatten_cons, List.length_append] at this
    omega
  have hcard : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup hws
  by_cases ha : a = 0
  · subst ha
    have hcover : ∀ ρ : PartialAssign n N, ind (Ev (.round ws k) 0 0 b ρ) ≤
        ∑ F ∈ ws.toFinset.powersetCard b, (∏ w ∈ F, ind (ρ w = none)) * 1 := by
      intro ρ
      have hnn : ∀ F ∈ ws.toFinset.powersetCard b, 0 ≤ (∏ w ∈ F, ind (ρ w = none)) * 1 :=
        fun F _ => mul_nonneg (Finset.prod_nonneg fun w _ => ind_nonneg _) zero_le_one
      by_cases h : Ev (.round ws k) 0 0 b ρ
      · obtain ⟨G, hG, -, h2⟩ := h
        rw [crit_round_succ, crit_zero, add_zero] at h2
        have hF0c : (ws.toFinset.filter (fun w => ρ w = none)).card = b := by
          rw [← h2, ← List.toFinset_card_of_nodup (hws.filter _)]
          congr 1
          ext w
          simp
        have hm : ws.toFinset.filter (fun w => ρ w = none) ∈ ws.toFinset.powersetCard b :=
          Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hF0c⟩
        refine le_trans ?_ (Finset.single_le_sum hnn hm)
        rw [Finset.prod_eq_one fun w hw => ind_true (Finset.mem_filter.1 hw).2, mul_one]
        exact ind_le_one _
      · rw [ind_false h]; exact Finset.sum_nonneg hnn
    have hE : ∀ F ∈ ws.toFinset.powersetCard b,
        expRho p (fun ρ : PartialAssign n N => (∏ w ∈ F, ind (ρ w = none)) * 1) = p ^ b := by
      intro F hF
      have h1 := prod_coord (N := N) p F (fun _ u => ind (u = none)) (fun _ => 1)
        (fun _ _ _ _ => rfl)
      unfold expRho
      rw [h1]
      simp only [wt_none, Finset.prod_const, mul_one, rw_sum, (Finset.mem_powersetCard.1 hF).2]
    calc expRho p (fun ρ => ind (Ev (.round ws k) 0 0 b ρ))
        ≤ expRho p (fun ρ : PartialAssign n N =>
            ∑ F ∈ ws.toFinset.powersetCard b, (∏ w ∈ F, ind (ρ w = none)) * 1) :=
          exp_mono p hp0 hp1 _ _ hcover
      _ = ∑ F ∈ ws.toFinset.powersetCard b, p ^ b := by
          rw [exp_sum]; exact Finset.sum_congr rfl hE
      _ = (ws.length.choose b : ℝ) * p ^ b := by
          rw [Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ N) ^ 0 * (q'.choose b : ℝ) * p ^ b := by
          rw [pow_zero, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.choose_le_choose b hLq
  · have : ∀ ρ : PartialAssign n N, ind (Ev (.round ws k) 0 a b ρ) = 0 := by
      intro ρ
      refine ind_false ?_
      rintro ⟨G, -, h1, -⟩
      rw [crit_zero] at h1
      exact ha h1.symm
    simp only [this, exp_const]
    positivity

theorem main {n N M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : RoundTree n N M) :
    ∀ (q' : ℕ), (∀ G : Bits n → Bits N, numQueries G t ≤ q') →
      (∀ G : Bits n → Bits N, (queriesOf G t).flatten.Nodup) → ∀ j a b : ℕ,
      expRho p (fun ρ => ind (Ev t j a b ρ)) ≤ ((2 : ℝ) ^ N) ^ a * (q'.choose b : ℝ) * p ^ b := by
  induction t with
  | output y =>
    intro q' _ _ j a b
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      refine le_trans (exp_mono p hp0 hp1 _ (fun _ => 1) fun ρ => ind_le_one _) ?_
      rw [exp_const]; simp
    · have : ∀ ρ : PartialAssign n N, ind (Ev (.output y : RoundTree n N M) j a b ρ) = 0 := by
        intro ρ
        refine ind_false ?_
        rintro ⟨G, -, h1, h2⟩
        rw [crit_output] at h1 h2
        exact hab ⟨h1.symm, h2.symm⟩
      simp only [this, exp_const]
      positivity
  | round ws k ih =>
    intro q' hq hnd j a b
    cases j with
    | zero => exact round_zero p hp0 hp1 ws k q' hq hnd a b
    | succ j =>
      refine round_succ p hp0 hp1 ws k q' hq hnd j a b fun c a' b' => ?_
      refine ih c (q' - ws.length) (fun G => ?_) (fun G => ?_) j a' b'
      · have := (sub_facts ws k q' hq hnd c G).2.1; omega
      · exact (sub_facts ws k q' hq hnd c G).2.2.1

theorem rhs_eq (n N q : ℕ) (s : ℝ) (hq : 1 ≤ q) (hs : 1 ≤ s) (t₀ t₁ : ℕ) :
    (2 : ℝ) ^ ((N : ℝ) * t₀ - ell n q s * t₁) =
      ((2 : ℝ) ^ N) ^ t₀ * ((q : ℝ) * (s / 2 ^ n)) ^ t₁ := by
  have hqs : (0 : ℝ) < (q : ℝ) * s := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e1 : (2 : ℝ) ^ ((N : ℝ) * t₀) = ((2 : ℝ) ^ N) ^ t₀ := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast, Real.rpow_natCast]
  have e2 : (2 : ℝ) ^ (-(ell n q s)) = (q : ℝ) * (s / 2 ^ n) := by
    unfold ell
    rw [neg_sub, Real.rpow_sub h2, Real.rpow_logb h2 (by norm_num) hqs, Real.rpow_natCast]
    ring
  have e3 : (2 : ℝ) ^ (-(ell n q s * t₁)) = ((q : ℝ) * (s / 2 ^ n)) ^ t₁ := by
    rw [← e2, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    congr 1; ring
  rw [sub_eq_add_neg, Real.rpow_add h2, e1, e3]

/-- The Critical Query bound in the form used later. -/
theorem cq {n N M : ℕ} (q : ℕ) (hq : 1 ≤ q) (s : ℝ) (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n)
    (t : RoundTree n N M) (hQ : ∀ G : Bits n → Bits N, numQueries G t ≤ q)
    (hNR : ∀ G : Bits n → Bits N, (queriesOf G t).flatten.Nodup) (j a b : ℕ) :
    expRho (s / 2 ^ n) (fun ρ => ind (Ev t j a b ρ)) ≤
      (2 : ℝ) ^ ((N : ℝ) * a - ell n q s * b) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [rhs_eq n N q s hq hs]
  refine le_trans (main (s / 2 ^ n) hp0 hp1 t q hQ hNR j a b) ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow q b

end CQ

namespace KC1
open StretchDepth CQ

theorem ell_pos (n q : ℕ) (s : ℝ) (hq : 1 ≤ q) (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) :
    0 < ell n q s ∧ ell n q s ≤ n := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) * s := by nlinarith
  unfold ell
  constructor
  · have : Real.logb 2 ((q : ℝ) * s) < Real.logb 2 ((2 : ℝ) ^ n) :=
      Real.logb_lt_logb (by norm_num) (by linarith) hqs
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    linarith
  · have : 0 ≤ Real.logb 2 ((q : ℝ) * s) := Real.logb_nonneg (by norm_num) h1
    linarith

theorem exists_jump (ℓ Nr τ : ℝ) (hℓ : 0 < ℓ) (hN : ℓ < Nr) (d : ℕ) (hd : 1 ≤ d) (t : ℕ → ℝ)
    (h0 : t 0 = 0) (hτ : 0 ≤ τ) (hd' : τ ≤ t d) :
    ∃ j < d, Nr * t j - ℓ * t (j + 1) ≤ -(τ * ((Nr - ℓ) / ((Nr / ℓ) ^ d - 1))) := by
  by_contra hcon
  push_neg at hcon
  have hr : 1 < Nr / ℓ := by rw [lt_div_iff₀ hℓ]; linarith
  have hrd : 0 < (Nr / ℓ) ^ d - 1 := by
    have := one_lt_pow₀ hr (by omega : d ≠ 0); linarith
  set α := (Nr - ℓ) / ((Nr / ℓ) ^ d - 1) with hα
  have hα0 : 0 < α := div_pos (by linarith) hrd
  set r := Nr / ℓ with hrdef
  have hr1 : 0 < r - 1 := by linarith
  let g : ℕ → ℝ := fun j => τ * α / ℓ * (r ^ j - 1) / (r - 1)
  have hg : ∀ j, g (j + 1) = r * g j + τ * α / ℓ := by
    intro j; simp only [g]; field_simp; ring
  have hstep : ∀ j, j < d → t j ≤ g j → t (j + 1) < g (j + 1) := by
    intro j hj hle
    have h1 := hcon j hj
    rw [hg]
    have h2 : ℓ * t (j + 1) < Nr * t j + τ * α := by linarith
    have h3 : t (j + 1) < r * t j + τ * α / ℓ := by
      have : r * t j + τ * α / ℓ = (Nr * t j + τ * α) / ℓ := by
        rw [hrdef]; field_simp
      rw [this, lt_div_iff₀ hℓ]; linarith
    have h4 : r * t j ≤ r * g j := mul_le_mul_of_nonneg_left hle (by linarith)
    linarith
  have hall : ∀ j, j ≤ d → t j ≤ g j := by
    intro j
    induction j with
    | zero => intro _; rw [h0]; simp [g]
    | succ j ih => intro hj; exact (hstep j (by omega) (ih (by omega))).le
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hlt := hstep d' (by omega) (hall d' (by omega))
  have hgd : g (d' + 1) = τ := by
    simp only [g]
    have e1 : r ^ (d' + 1) - 1 ≠ 0 := hrd.ne'
    have e2 : ℓ * (r - 1) = Nr - ℓ := by rw [hrdef]; field_simp
    rw [hα]
    field_simp
    linear_combination (-τ) * e2
  linarith

theorem crit_le {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N) (t : RoundTree n N M)
    (j : ℕ) : crit ρ G t j ≤ numQueries G t := by
  unfold crit numQueries
  refine (List.length_filter_le _ _).trans ?_
  exact ((List.take_sublist j _).flatten).length_le

theorem crit_all {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N) (t : RoundTree n N M)
    (d : ℕ) (h : numRounds G t ≤ d) : crit ρ G t d = critTotal ρ G t := by
  unfold crit critTotal
  rw [List.take_of_length_le h]

end KC1

open StretchDepth CQ KC1 in
theorem KC1_sol {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
    (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) (H : Bits m → RoundTree n N M)
    (hH : IsConstruction H q d) (hNR : NoRepeat H) (x : Bits m) (τ : ℝ) (hτ : 0 ≤ τ) :
    probRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
        ∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty) ≤
      (d : ℝ) * ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) := by
  classical
  obtain ⟨hl0, hln⟩ := ell_pos n q s hq hs hqs
  have hlN : ell n q s < N := lt_of_le_of_lt hln (by exact_mod_cast hN)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hcover : ∀ ρ : PartialAssign n N,
      ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty) ≤
        ∑ j ∈ Finset.range d, ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (q + 1),
          (if (N : ℝ) * a - ell n q s * b ≤ -(τ * alpha N (ell n q s) d) then
            ind (Ev (H x) j a b ρ) else 0) := by
    intro ρ
    have hnn : ∀ j a b : ℕ, (0 : ℝ) ≤
        (if (N : ℝ) * a - ell n q s * b ≤ -(τ * alpha N (ell n q s) d) then
          ind (Ev (H x) j a b ρ) else 0) := by
      intro j a b; split_ifs
      · exact ind_nonneg _
      · exact le_refl _
    by_cases h : ∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty
    · rw [ind_true h]
      obtain ⟨k, hk, y, hy⟩ := h
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨G, hG, hc, -⟩ := hy
      have hjump := exists_jump (ell n q s) N τ hl0 hlN d hd (fun j => (crit ρ G (H x) j : ℝ))
        (by simp [CQ.crit_zero]) hτ
        (by rw [crit_all ρ G (H x) d (hH G x).2, hc]; exact hk)
      obtain ⟨j, hj, hjle⟩ := hjump
      have ha : crit ρ G (H x) j ∈ Finset.range (q + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le ((crit_le ρ G (H x) j).trans (hH G x).1))
      have hb : crit ρ G (H x) (j + 1) ∈ Finset.range (q + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le ((crit_le ρ G (H x) (j + 1)).trans (hH G x).1))
      have hterm : (1 : ℝ) =
          (if (N : ℝ) * (crit ρ G (H x) j : ℕ) - ell n q s * (crit ρ G (H x) (j + 1) : ℕ) ≤
            -(τ * alpha N (ell n q s) d) then
            ind (Ev (H x) j (crit ρ G (H x) j) (crit ρ G (H x) (j + 1)) ρ) else 0) := by
        rw [if_pos (by simpa [alpha] using hjle), ind_true ⟨G, hG, rfl, rfl⟩]
      rw [hterm]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hnn j a b) (Finset.mem_range.2 hj))
      refine le_trans ?_ (Finset.single_le_sum (fun a _ =>
        Finset.sum_nonneg fun b _ => hnn j a b) ha)
      exact Finset.single_le_sum (f := fun b => if (N : ℝ) * (crit ρ G (H x) j : ℕ) -
          ell n q s * (b : ℕ) ≤ -(τ * alpha N (ell n q s) d) then
          ind (Ev (H x) j (crit ρ G (H x) j) b ρ) else 0) (fun b _ => hnn j _ b) hb
    · rw [ind_false h]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hnn j a b
  have hterm : ∀ j a b : ℕ, expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
      if (N : ℝ) * a - ell n q s * b ≤ -(τ * alpha N (ell n q s) d) then
        ind (Ev (H x) j a b ρ) else 0) ≤ (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) := by
    intro j a b
    split_ifs with hc
    · refine le_trans (cq q hq s hs hqs (H x) (fun G => (hH G x).1) (fun G => hNR G x) j a b) ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    · rw [exp_const]; positivity
  calc probRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)
      = expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)) := rfl
    _ ≤ expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ∑ j ∈ Finset.range d, ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (q + 1),
            (if (N : ℝ) * a - ell n q s * b ≤ -(τ * alpha N (ell n q s) d) then
              ind (Ev (H x) j a b ρ) else 0)) := exp_mono _ hp0 hp1 _ _ hcover
    _ = ∑ j ∈ Finset.range d, ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (q + 1),
          expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
            if (N : ℝ) * a - ell n q s * b ≤ -(τ * alpha N (ell n q s) d) then
              ind (Ev (H x) j a b ρ) else 0) := by
        rw [exp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [exp_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [exp_sum]
    _ ≤ ∑ _j ∈ Finset.range d, ∑ _a ∈ Finset.range (q + 1), ∑ _b ∈ Finset.range (q + 1),
          (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hterm j a b
    _ = (d : ℝ) * ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring


namespace KC2
open StretchDepth
open Classical

theorem wt_insert {n : ℕ} (p : ℝ) (w : Bits n) (t : Finset (Bits n)) (hw : w ∉ t) :
    p * setWeight p t = (1 - p) * setWeight p (insert w t) := by
  unfold setWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [if_neg hw, if_pos (Finset.mem_insert_self w t)]
  have : ∏ x ∈ Finset.univ.erase w, (if x ∈ t then p else 1 - p) =
      ∏ x ∈ Finset.univ.erase w, (if x ∈ insert w t then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hx, false_or]
  rw [this]; ring

theorem wt_nonneg {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Bits n)) :
    0 ≤ setWeight p S := by
  unfold setWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

theorem wt_sum {n : ℕ} (p : ℝ) : ∑ S : Finset (Bits n), setWeight p S = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Bits n => p) (fun _ => 1 - p) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold setWeight
  rw [Finset.prod_ite]
  congr 2
  · ext x; simp
  · ext x; simp

theorem planted_sum {n : ℕ} (p : ℝ) (w : Bits n) (h : Finset (Bits n) → ℝ) :
    p * ∑ S : Finset (Bits n), setWeight p S * h (insert w S) =
      ∑ S : Finset (Bits n), setWeight p S * (if w ∈ S then h S else 0) := by
  have hu : (Finset.univ : Finset (Finset (Bits n))) =
      (insert w (Finset.univ.erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  have hw : w ∉ Finset.univ.erase w := Finset.notMem_erase w _
  rw [hu, Finset.sum_powerset_insert hw, Finset.sum_powerset_insert hw, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hnt : ∀ t ∈ (Finset.univ.erase w).powerset, w ∉ t :=
    fun t ht hwt => hw (Finset.mem_powerset.1 ht hwt)
  rw [Finset.sum_congr rfl (fun t ht => show setWeight p t * (if w ∈ t then h t else 0) = 0 by
      rw [if_neg (hnt t ht), mul_zero]), Finset.sum_const_zero, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.insert_idem, if_pos (Finset.mem_insert_self w t)]
  have := wt_insert p w t (hnt t ht)
  linear_combination h (insert w t) * this

theorem subset_prob {n : ℕ} (p : ℝ) (C : Finset (Bits n)) :
    ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) = p ^ C.card := by
  induction C using Finset.induction_on with
  | empty => simp [wt_sum]
  | insert w C hw ih =>
    rw [Finset.card_insert_of_notMem hw, pow_succ, ← ih, mul_comm]
    have e : ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) =
        ∑ S : Finset (Bits n), setWeight p S * (if C ⊆ insert w S then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      refine if_congr ?_ rfl rfl
      exact (Finset.subset_insert_iff_of_notMem hw).symm
    rw [e, planted_sum p w (fun S => if C ⊆ S then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    by_cases h1 : w ∈ S
    · by_cases h2 : C ⊆ S
      · rw [if_pos h1, if_pos h2, if_pos (Finset.insert_subset h1 h2)]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((Finset.subset_insert w C).trans h))]
    · rw [if_neg h1, if_neg (fun h => h1 (h (Finset.mem_insert_self w C)))]

theorem exact_prob {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : List (Bits n))
    (hL : L.Nodup) (k : ℕ) :
    ∑ S : Finset (Bits n), setWeight p S *
      (if (L.filter (fun w => decide (w ∈ S))).length = k then (1 : ℝ) else 0) ≤
      (L.length.choose k : ℝ) * p ^ k := by
  have hpt : ∀ S : Finset (Bits n),
      (if (L.filter (fun w => decide (w ∈ S))).length = k then (1 : ℝ) else 0) ≤
        ∑ C ∈ Finset.powersetCard k L.toFinset, (if C ⊆ S then (1 : ℝ) else 0) := by
    intro S
    split_ifs with h
    · have hnd : (L.filter (fun w => decide (w ∈ S))).Nodup := hL.filter _
      have hmem : (L.filter (fun w => decide (w ∈ S))).toFinset ∈
          Finset.powersetCard k L.toFinset := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun w hw => ?_, by rw [List.toFinset_card_of_nodup hnd, h]⟩
        simp only [List.mem_toFinset, List.mem_filter] at hw ⊢
        exact hw.1
      have hsub : (L.filter (fun w => decide (w ∈ S))).toFinset ⊆ S := by
        intro w hw
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact hw.2
      calc (1 : ℝ) = (if (L.filter (fun w => decide (w ∈ S))).toFinset ⊆ S then (1 : ℝ) else 0) :=
            (if_pos hsub).symm
        _ ≤ _ := Finset.single_le_sum (f := fun C => if C ⊆ S then (1 : ℝ) else 0)
            (fun C _ => by split_ifs <;> norm_num) hmem
    · exact Finset.sum_nonneg fun C _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ S : Finset (Bits n), setWeight p S *
        ∑ C ∈ Finset.powersetCard k L.toFinset, (if C ⊆ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (wt_nonneg p hp0 hp1 S)
    _ = ∑ C ∈ Finset.powersetCard k L.toFinset, ∑ S : Finset (Bits n),
          setWeight p S * (if C ⊆ S then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ C ∈ Finset.powersetCard k L.toFinset, p ^ k := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [subset_prob, (Finset.mem_powersetCard.1 hC).2]
    _ = (L.length.choose k : ℝ) * p ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, List.toFinset_card_of_nodup hL,
          nsmul_eq_mul]

theorem queries_congr {n N M : ℕ} (G G' : Bits n → Bits N) (t : RoundTree n N M)
    (h : ∀ w ∈ (queriesOf G t).flatten, G' w = G w) :
    queriesOf G' t = queriesOf G t ∧ run G' t = run G t := by
  induction t with
  | output y => exact ⟨rfl, rfl⟩
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append] at h
    have hans : (fun i : Fin ws.length => G' (ws.get i)) = fun i => G (ws.get i) := by
      funext i; exact h _ (Or.inl (List.get_mem ws i))
    simp only [queriesOf, run]
    rw [hans]
    obtain ⟨h1, h2⟩ := ih _ (fun w hw => h w (Or.inr hw))
    exact ⟨by rw [h1], h2⟩

/-- The free set of a partial assignment. -/
noncomputable def fr {n N : ℕ} (ρ : PartialAssign n N) : Finset (Bits n) :=
  Finset.univ.filter fun w => ρ w = none

theorem class_size {n N M : ℕ} (ρ : PartialAssign n N) (t : RoundTree n N M) (k : ℕ)
    (G0 : Bits n → Bits N) (h0 : Extends G0 ρ) (hk : critTotal ρ G0 t = k) :
    (2 ^ N) ^ ((fr ρ).card - k) ≤
      (Finset.univ.filter fun G : Bits n → Bits N =>
        (Extends G ρ ∧ critTotal ρ G t = k) ∧ run G t = run G0 t).card := by
  set Qf := (queriesOf G0 t).flatten.filter fun w => ρ w = none with hQf
  set D := fr ρ \ Qf.toFinset with hDdef
  have hD : (fr ρ).card - k ≤ D.card := by
    have h1 := Finset.le_card_sdiff Qf.toFinset (fr ρ)
    rw [← hDdef] at h1
    have h2 := List.toFinset_card_le Qf
    have h3 : Qf.length = k := hk
    omega
  let Φ : (D → Bits N) → (Bits n → Bits N) := fun φ w => if h : w ∈ D then φ ⟨w, h⟩ else G0 w
  have hΦ : ∀ φ w, w ∉ D → Φ φ w = G0 w := fun φ w h => dif_neg h
  have hinj : Function.Injective Φ := by
    intro φ ψ h
    funext ⟨w, hw⟩
    have := congrFun h w
    simpa [Φ, hw] using this
  have hmem : ∀ φ, Φ φ ∈ (Finset.univ.filter fun G : Bits n → Bits N =>
        (Extends G ρ ∧ critTotal ρ G t = k) ∧ run G t = run G0 t) := by
    intro φ
    have hQ : ∀ w ∈ (queriesOf G0 t).flatten, Φ φ w = G0 w := by
      intro w hw
      apply hΦ
      intro hd
      rw [Finset.mem_sdiff] at hd
      apply hd.2
      have hf : ρ w = none := by simpa [fr] using hd.1
      rw [List.mem_toFinset, hQf, List.mem_filter]
      exact ⟨hw, by simp [hf]⟩
    obtain ⟨e1, e2⟩ := queries_congr G0 (Φ φ) t hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, e2⟩
    · intro w z hz
      rw [hΦ]
      · exact h0 w z hz
      · intro hd
        have := (Finset.mem_sdiff.1 hd).1
        simp [fr, hz] at this
    · unfold critTotal; rw [e1]; exact hk
  calc (2 ^ N) ^ ((fr ρ).card - k) ≤ (2 ^ N) ^ D.card := Nat.pow_le_pow_right (by positivity) hD
    _ = Fintype.card (D → Bits N) := by
        rw [Fintype.card_fun, Fintype.card_coe]; congr 1; simp [Bits]
    _ = (Finset.univ.image Φ).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card (by
        intro G hG
        obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hG
        exact hmem φ)

theorem Y_bound {n N M : ℕ} (ρ : PartialAssign n N) (t : RoundTree n N M) (k : ℕ) :
    (Y ρ t k).card * (2 ^ N) ^ ((fr ρ).card - k) ≤
      (Finset.univ.filter fun G : Bits n → Bits N => Extends G ρ ∧ critTotal ρ G t = k).card := by
  have hmap : ∀ G ∈ (Finset.univ.filter fun G : Bits n → Bits N =>
      Extends G ρ ∧ critTotal ρ G t = k), run G t ∈ Y ρ t k := by
    intro G hG
    have := (Finset.mem_filter.1 hG).2
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨G, this.1, this.2, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨G0, h0, hk, rfl⟩ := hy
  rw [Finset.filter_filter]
  exact class_size ρ t k G0 h0 hk

theorem reindex {n N : ℕ} (G : Bits n → Bits N) (A : PartialAssign n N → ℝ) :
    ∑ ρ : PartialAssign n N, (if Extends G ρ then A ρ else 0) =
      ∑ S : Finset (Bits n), A (freeOn G S) := by
  rw [← Finset.sum_filter]
  have hl : ∀ ρ : PartialAssign n N, Extends G ρ → freeOn G (fr ρ) = ρ := by
    intro ρ hE
    funext w
    cases h : ρ w with
    | none => simp [freeOn, fr, h]
    | some z => simp [freeOn, fr, h, hE w z h]
  refine Finset.sum_bij' (fun ρ _ => fr ρ) (fun S _ => freeOn G S) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_ ?_
  · intro S _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w z h
    unfold freeOn at h
    split_ifs at h
    exact (Option.some.inj h)
  · intro ρ hρ
    exact hl ρ (Finset.mem_filter.1 hρ).2
  · intro S _
    ext w
    simp [fr, freeOn]
  · intro ρ hρ
    rw [hl ρ (Finset.mem_filter.1 hρ).2]

theorem rw_freeOn {n N : ℕ} (p : ℝ) (G : Bits n → Bits N) (S : Finset (Bits n)) :
    restrWeight p (freeOn G S) * ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) =
      setWeight p S := by
  have e : Finset.univ.filter (fun w => w ∉ S) = Sᶜ := by ext; simp
  have h1 : ∏ w : Bits n, (if w ∈ S then (1 : ℝ) else 2 ^ N) =
      ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, e, Finset.card_compl]
  unfold restrWeight setWeight
  rw [← h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases h : w ∈ S
  · simp [freeOn, h]
  · simp [freeOn, h]

theorem crit_freeOn {n N M : ℕ} (G : Bits n → Bits N) (S : Finset (Bits n))
    (t : RoundTree n N M) :
    critTotal (freeOn G S) G t =
      ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length := by
  unfold critTotal
  congr 1
  refine List.filter_congr fun w _ => ?_
  by_cases h : w ∈ S <;> simp [freeOn, h]

theorem rw_nonneg {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : PartialAssign n N) :
    0 ≤ restrWeight p ρ := by
  unfold restrWeight
  refine Finset.prod_nonneg fun w _ => ?_
  split_ifs
  · exact hp0
  · exact div_nonneg (sub_nonneg.2 hp1) (by positivity)

theorem main {n N M : ℕ} (t : RoundTree n N M) (q k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ G : Bits n → Bits N, (queriesOf G t).flatten.length ≤ q)
    (hnd : ∀ G : Bits n → Bits N, (queriesOf G t).flatten.Nodup) :
    expRho p (fun ρ : PartialAssign n N => ((Y ρ t k).card : ℝ)) ≤
      ((2 : ℝ) ^ N) ^ k * ((q : ℝ) * p) ^ k := by
  have hc : (0 : ℝ) < 2 ^ N := by positivity
  unfold expRho
  -- step 1
  have h1 : ∀ ρ : PartialAssign n N, restrWeight p ρ * ((Y ρ t k).card : ℝ) ≤
      ∑ G : Bits n → Bits N, (if Extends G ρ ∧ critTotal ρ G t = k then
        restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) := by
    intro ρ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hY : ((Y ρ t k).card : ℝ) * ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) ≤
        ((Finset.univ.filter fun G : Bits n → Bits N =>
          Extends G ρ ∧ critTotal ρ G t = k).card : ℝ) := by
      exact_mod_cast Y_bound ρ t k
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) := by positivity
    have : ((Y ρ t k).card : ℝ) ≤ ((Finset.univ.filter fun G : Bits n → Bits N =>
          Extends G ρ ∧ critTotal ρ G t = k).card : ℝ) / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) := by
      rw [le_div_iff₀ hpos]; exact hY
    calc restrWeight p ρ * ((Y ρ t k).card : ℝ) ≤ restrWeight p ρ * _ :=
          mul_le_mul_of_nonneg_left this (rw_nonneg p hp0 hp1 ρ)
      _ = _ := by ring
  -- per (G, S) term
  have h4 : ∀ (G : Bits n → Bits N) (S : Finset (Bits n)),
      (if critTotal (freeOn G S) G t = k then
        restrWeight p (freeOn G S) / ((2 : ℝ) ^ N) ^ ((fr (freeOn G S)).card - k) else 0) =
      ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * (setWeight p S *
        (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
          then (1 : ℝ) else 0)) := by
    intro G S
    rw [crit_freeOn]
    split_ifs with h
    · have hfr : fr (freeOn G S) = S := by ext w; simp [fr, freeOn]
      have hkS : k ≤ S.card := by
        rw [← h, ← List.toFinset_card_of_nodup ((hnd G).filter _)]
        refine Finset.card_le_card fun w hw => ?_
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact hw.2
      have hS : S.card ≤ Fintype.card (Bits n) := Finset.card_le_univ S
      rw [hfr, ← rw_freeOn p G S, mul_one]
      have e : ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) =
          ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) * ((2 : ℝ) ^ N) ^ (S.card - k) *
            ((2 : ℝ) ^ N) ^ k := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e]
      field_simp
    · simp
  have h5 : ∀ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
        (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
          then (1 : ℝ) else 0) ≤ ((q : ℝ) * p) ^ k := by
    intro G
    refine (exact_prob p hp0 hp1 _ (hnd G) k).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := (Nat.choose_le_choose k (hq G)).trans (Nat.choose_le_pow q k)
    exact_mod_cast this
  have hcard : ((Fintype.card (Bits n → Bits N) : ℕ) : ℝ) =
      ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) := by
    rw [Fintype.card_fun]; push_cast; congr 1; simp [Bits]
  calc ∑ ρ : PartialAssign n N, restrWeight p ρ * ((Y ρ t k).card : ℝ)
      ≤ ∑ ρ : PartialAssign n N, ∑ G : Bits n → Bits N,
        (if Extends G ρ ∧ critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) :=
        Finset.sum_le_sum fun ρ _ => h1 ρ
    _ = ∑ G : Bits n → Bits N, ∑ ρ : PartialAssign n N,
        (if Extends G ρ then (if critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun ρ _ => ?_
        rw [ite_and]
    _ = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
        ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * (setWeight p S *
          (if ((queriesOf G t).flatten.filter (fun w => decide (w ∈ S))).length = k
            then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [reindex G (fun ρ => if critTotal ρ G t = k then
          restrWeight p ρ / ((2 : ℝ) ^ N) ^ ((fr ρ).card - k) else 0)]
        exact Finset.sum_congr rfl fun S _ => h4 G S
    _ ≤ ∑ G : Bits n → Bits N,
        ((2 : ℝ) ^ N) ^ k / ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) * ((q : ℝ) * p) ^ k := by
        refine Finset.sum_le_sum fun G _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h5 G) (by positivity)
    _ = ((2 : ℝ) ^ N) ^ k * ((q : ℝ) * p) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp

end KC2

open StretchDepth KC2 in
theorem KC2_sol {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
    (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) (H : Bits m → RoundTree n N M)
    (hH : IsConstruction H q d) (hNR : NoRepeat H) (x : Bits m) (k : ℕ) (hk : k ≤ q) :
    expRho (s / 2 ^ n) (fun ρ : PartialAssign n N => ((Y ρ (H x) k).card : ℝ)) ≤
      (2 : ℝ) ^ (((N : ℝ) - ell n q s) * k) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 < s := by linarith
  have hsn : s < 2 ^ n := by nlinarith
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by rw [div_le_one h2n]; exact hsn.le
  have hm := main (H x) q k (s / 2 ^ n) hp0 hp1 (fun G => (hH G x).1) (fun G => hNR G x)
  refine hm.trans (le_of_eq ?_)
  have hqs0 : (0 : ℝ) < q * s := by positivity
  have hX : (2 : ℝ) ^ ((N : ℝ) - ell n q s) = 2 ^ N * ((q : ℝ) * s) / 2 ^ n := by
    unfold ell
    rw [show (N : ℝ) - ((n : ℝ) - Real.logb 2 ((q : ℝ) * s)) =
      (N : ℝ) - n + Real.logb 2 ((q : ℝ) * s) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hqs0]
    ring
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, hX, ← mul_pow]
  congr 1
  ring


namespace DAG
open StretchDepth CQ

theorem exp_add {n N : ℕ} (p : ℝ) (f g : PartialAssign n N → ℝ) :
    expRho p (fun ρ => f ρ + g ρ) = expRho p f + expRho p g := by
  unfold expRho
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem exp_cmul {n N : ℕ} (p c : ℝ) (f : PartialAssign n N → ℝ) :
    expRho p (fun ρ => c * f ρ) = c * expRho p f := by
  unfold expRho
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem Y_card_le {n N M : ℕ} (ρ : PartialAssign n N) (t : RoundTree n N M) (k : ℕ) :
    ((Y ρ t k).card : ℝ) ≤ 2 ^ M := by
  have h : (Y ρ t k).card ≤ Fintype.card (Bits M) := Finset.card_le_univ _
  have h2 : Fintype.card (Bits M) = 2 ^ M := by simp [Bits]
  rw [h2] at h
  exact_mod_cast h

/-- arithmetic of the balancing threshold -/
theorem arith (ℓ Nr Mr : ℝ) (hℓ : 0 < ℓ) (hN : ℓ < Nr) (hM : 0 ≤ Mr) (d : ℕ) (hd : 1 ≤ d) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      (Nr - ℓ) * τ = Mr - Mr * (ℓ / Nr) ^ d ∧
      Mr - τ * ((Nr - ℓ) / ((Nr / ℓ) ^ d - 1)) = Mr - Mr * (ℓ / Nr) ^ d := by
  have hN0 : 0 < Nr := by linarith
  have hr : 1 < Nr / ℓ := by rw [lt_div_iff₀ hℓ]; linarith
  have hD : 0 < (Nr / ℓ) ^ d - 1 := by
    have := one_lt_pow₀ hr (by omega : d ≠ 0); linarith
  have hβ : 0 < Nr - ℓ := by linarith
  have hinv : (ℓ / Nr) ^ d = 1 / (Nr / ℓ) ^ d := by
    rw [one_div, ← inv_pow, inv_div]
  set R := (Nr / ℓ) ^ d with hR
  have hR0 : 0 < R := by linarith
  refine ⟨Mr * (R - 1) / ((Nr - ℓ) * R), by positivity, ?_, ?_⟩
  · rw [hinv]; field_simp
  · rw [hinv]; field_simp

end DAG

open StretchDepth CQ DAG in
theorem DAG_sol {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
    (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) (H : Bits m → RoundTree n N M)
    (hH : IsConstruction H q d) (hNR : NoRepeat H) (x : Bits m) :
    expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
        ∑ k ∈ Finset.range (q + 1), ((Y ρ (H x) k).card : ℝ)) ≤
      ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
        (2 : ℝ) ^ ((M : ℝ) - M * (ell n q s / N) ^ d) := by
  classical
  obtain ⟨hl0, hln⟩ := KC1.ell_pos n q s hq hs hqs
  have hlN : ell n q s < N := lt_of_le_of_lt hln (by exact_mod_cast hN)
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  obtain ⟨τ, hτ, hβτ, hMτ⟩ := arith (ell n q s) N M hl0 hlN (Nat.cast_nonneg M) d hd
  set E := (M : ℝ) - M * (ell n q s / N) ^ d with hE
  have hk1 := KC1_sol hN q d hq hd s hs hqs H hH hNR x τ hτ
  have hB : expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
      ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)) ≤
      (d : ℝ) * ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) := hk1
  have hpt : ∀ (ρ : PartialAssign n N) (k : ℕ), ((Y ρ (H x) k).card : ℝ) ≤
      (if (k : ℝ) < τ then ((Y ρ (H x) k).card : ℝ) else 0) +
        (2 : ℝ) ^ M * ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty) := by
    intro ρ k
    have hi := ind_nonneg (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)
    have h2 : (0 : ℝ) < 2 ^ M := by positivity
    by_cases hkτ : (k : ℝ) < τ
    · rw [if_pos hkτ]
      have := mul_nonneg h2.le hi
      linarith
    · rw [if_neg hkτ, zero_add]
      by_cases hne : (Y ρ (H x) k).Nonempty
      · rw [ind_true ⟨k, not_lt.1 hkτ, hne⟩, mul_one]
        exact Y_card_le ρ (H x) k
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg h2.le hi
  have hterm : ∀ k : ℕ, k ∈ Finset.range (q + 1) →
      expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
        (if (k : ℝ) < τ then ((Y ρ (H x) k).card : ℝ) else 0) +
          (2 : ℝ) ^ M * ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)) ≤
      (2 : ℝ) ^ E + (2 : ℝ) ^ M *
        ((d : ℝ) * ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d))) := by
    intro k hk
    rw [exp_add, exp_cmul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hB (by positivity))
    by_cases hkτ : (k : ℝ) < τ
    · simp only [if_pos hkτ]
      refine (KC2_sol hN q d hq hd s hs hqs H hH hNR x k
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [← hβτ]
      exact mul_le_mul_of_nonneg_left hkτ.le (by linarith)
    · simp only [if_neg hkτ]
      rw [exp_const]; positivity
  have hcomb : (2 : ℝ) ^ M * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)) = (2 : ℝ) ^ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    have hh : (M : ℝ) + -(τ * alpha N (ell n q s) d) = E := by
      have : (M : ℝ) - τ * alpha N (ell n q s) d = E := hMτ
      linarith
    rw [hh]
  calc expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ∑ k ∈ Finset.range (q + 1), ((Y ρ (H x) k).card : ℝ))
      ≤ expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ∑ k ∈ Finset.range (q + 1),
            ((if (k : ℝ) < τ then ((Y ρ (H x) k).card : ℝ) else 0) +
              (2 : ℝ) ^ M * ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty))) :=
        exp_mono _ hp0 hp1 _ _ fun ρ => Finset.sum_le_sum fun k _ => hpt ρ k
    _ = ∑ k ∈ Finset.range (q + 1), expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
            (if (k : ℝ) < τ then ((Y ρ (H x) k).card : ℝ) else 0) +
              (2 : ℝ) ^ M * ind (∃ k : ℕ, τ ≤ k ∧ (Y ρ (H x) k).Nonempty)) := by
        rw [exp_sum]
    _ ≤ ∑ _k ∈ Finset.range (q + 1), ((2 : ℝ) ^ E + (2 : ℝ) ^ M *
          ((d : ℝ) * ((q : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(τ * alpha N (ell n q s) d)))) :=
        Finset.sum_le_sum hterm
    _ = ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) * (2 : ℝ) ^ E := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hcomb]; push_cast; ring


namespace SDN
open StretchDepth

variable {n N M : ℕ}

/-- look up `w` in the batch `new` with answers `ans` -/
def look (new : List (Bits n)) (ans : Fin new.length → Bits N) (w : Bits n) : Option (Bits N) :=
  if h : w ∈ new then some (ans ⟨new.idxOf w, List.idxOf_lt_length_of_mem h⟩) else none

def upd (mem : Bits n → Option (Bits N)) (new : List (Bits n)) (ans : Fin new.length → Bits N) :
    Bits n → Option (Bits N) :=
  fun w => match mem w with
    | some a => some a
    | none => look new ans w

def newOf (mem : Bits n → Option (Bits N)) (ws : List (Bits n)) : List (Bits n) :=
  (ws.filter (fun w => (mem w).isNone)).dedup

def trans : (Bits n → Option (Bits N)) → RoundTree n N M → RoundTree n N M
  | _, .output y => .output y
  | mem, .round ws k =>
    .round (newOf mem ws) (fun ans =>
      trans (upd mem (newOf mem ws) ans)
        (k (fun i => ((upd mem (newOf mem ws) ans) (ws.get i)).getD (fun _ => false))))

def Cons (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) : Prop :=
  ∀ w a, mem w = some a → a = G w

theorem look_G (G : Bits n → Bits N) (new : List (Bits n)) (w : Bits n) :
    look new (fun i => G (new.get i)) w = if w ∈ new then some (G w) else none := by
  unfold look
  by_cases h : w ∈ new
  · rw [dif_pos h, if_pos h]
    show some (G (new.get _)) = some (G w)
    rw [List.idxOf_get (a := w) (l := new)]
  · rw [dif_neg h, if_neg h]

theorem cons_upd (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (new : List (Bits n)) : Cons G (upd mem new (fun i => G (new.get i))) := by
  intro w a h
  unfold upd at h
  cases hm : mem w with
  | some b => rw [hm] at h; exact (Option.some.inj h).symm.trans (hc w b hm)
  | none =>
    rw [hm] at h
    simp only [look_G] at h
    split_ifs at h with h1
    cases h; rfl

theorem upd_ws (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (ws : List (Bits n)) (w : Bits n) (hw : w ∈ ws) :
    upd mem (newOf mem ws) (fun i => G ((newOf mem ws).get i)) w = some (G w) := by
  unfold upd
  cases hm : mem w with
  | some b => rw [hc w b hm]
  | none =>
    simp only
    rw [look_G, if_pos]
    unfold newOf
    rw [List.mem_dedup, List.mem_filter]
    exact ⟨hw, by simp [hm]⟩

theorem upd_some (mem : Bits n → Option (Bits N)) (new : List (Bits n))
    (ans : Fin new.length → Bits N) (w : Bits n) (hw : w ∈ new) :
    upd mem new ans w ≠ none := by
  unfold upd
  cases mem w with
  | some b => simp
  | none => simp [look, hw]

theorem upd_none (mem : Bits n → Option (Bits N)) (new : List (Bits n))
    (ans : Fin new.length → Bits N) (w : Bits n) (h : upd mem new ans w = none) :
    mem w = none := by
  unfold upd at h
  cases hm : mem w with
  | some b => rw [hm] at h; cases h
  | none => rfl

/-- the key step: in a real run, the continuation receives the true answers -/
theorem step_ans (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (ws : List (Bits n)) :
    (fun i : Fin ws.length => ((upd mem (newOf mem ws) (fun j => G ((newOf mem ws).get j)))
      (ws.get i)).getD (fun _ => false)) = fun i => G (ws.get i) := by
  funext i
  rw [upd_ws G mem hc ws _ (List.get_mem _ _)]
  rfl

theorem run_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem → run G (trans mem t) = run G t := by
  induction t with
  | output y => intro mem _; rfl
  | round ws k ih =>
    intro mem hc
    simp only [trans, run]
    rw [step_ans G mem hc ws]
    exact ih _ _ (cons_upd G mem hc _)

theorem queries_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem →
      (queriesOf G (trans mem t)).flatten.Nodup ∧
      ∀ w ∈ (queriesOf G (trans mem t)).flatten, mem w = none := by
  induction t with
  | output y => intro mem _; simp [trans, queriesOf]
  | round ws k ih =>
    intro mem hc
    simp only [trans, queriesOf]
    rw [step_ans G mem hc ws]
    obtain ⟨h1, h2⟩ := ih (fun i => G (ws.get i)) _ (cons_upd G mem hc (newOf mem ws))
    simp only [List.flatten_cons]
    have hnew : ∀ w ∈ newOf mem ws, mem w = none := by
      intro w hw
      unfold newOf at hw
      rw [List.mem_dedup, List.mem_filter] at hw
      simpa using hw.2
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_dedup _, h1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact upd_some mem _ _ a ha (h2 a hb)
    · intro w hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · exact hnew w hw
      · exact upd_none mem _ _ w (h2 w hw)

theorem counts_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem →
      numQueries G (trans mem t) ≤ numQueries G t ∧ numRounds G (trans mem t) = numRounds G t := by
  induction t with
  | output y => intro mem _; simp [trans, numQueries, numRounds, queriesOf]
  | round ws k ih =>
    intro mem hc
    unfold numQueries numRounds at *
    simp only [trans, queriesOf]
    rw [step_ans G mem hc ws]
    obtain ⟨h1, h2⟩ := ih (fun i => G (ws.get i)) _ (cons_upd G mem hc (newOf mem ws))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    refine ⟨?_, by omega⟩
    have hl : (newOf mem ws).length ≤ ws.length := by
      unfold newOf
      exact ((List.dedup_sublist _).trans List.filter_sublist).length_le
    omega

end SDN

open StretchDepth in
theorem SDN_sol {n N m M : ℕ} (H : Bits m → RoundTree n N M) (q d : ℕ)
    (hH : IsConstruction H q d) :
    ∃ H' : Bits m → RoundTree n N M, IsConstruction H' q d ∧ NoRepeat H' ∧
      ∀ (G : Bits n → Bits N) (x : Bits m), run G (H' x) = run G (H x) := by
  have hc0 : ∀ G : Bits n → Bits N, SDN.Cons G (fun _ => none) := by
    intro G w a h; cases h
  refine ⟨fun x => SDN.trans (fun _ => none) (H x), ?_, ?_, ?_⟩
  · intro G x
    obtain ⟨h1, h2⟩ := SDN.counts_trans G (H x) _ (hc0 G)
    obtain ⟨h3, h4⟩ := hH G x
    exact ⟨h1.trans h3, h2 ▸ h4⟩
  · intro G x
    exact (SDN.queries_trans G (H x) _ (hc0 G)).1
  · intro G x
    exact SDN.run_trans G (H x) _ (hc0 G)


namespace L1
open StretchDepth CQ DAG

theorem critTotal_le {n N M : ℕ} (ρ : PartialAssign n N) (G : Bits n → Bits N)
    (t : RoundTree n N M) : critTotal ρ G t ≤ numQueries G t := by
  unfold critTotal numQueries
  exact List.length_filter_le _ _

theorem poly_le (q d : ℝ) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    (q + 1) * (d * (q + 1) ^ 2 + 1) ≤ (2 * (q * d)) ^ 4 := by
  have a : q + 1 ≤ 2 * q := by linarith
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have b : d * (q + 1) ^ 2 + 1 ≤ 5 * (d * q ^ 2) := by
    have h1 : (q + 1) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
    have h2 : d * (q + 1) ^ 2 ≤ d * (4 * q ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 1 ≤ d * q ^ 2 := by nlinarith
    linarith
  have hb0 : 0 ≤ d * (q + 1) ^ 2 + 1 := by positivity
  have c : (q + 1) * (d * (q + 1) ^ 2 + 1) ≤ (2 * q) * (5 * (d * q ^ 2)) :=
    mul_le_mul a b hb0 (by linarith)
  have hq34 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq (by norm_num)
  have hd14 : d ≤ d ^ 4 := by
    have := pow_le_pow_right₀ hd (by norm_num : 1 ≤ 4); simpa using this
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have e : q ^ 3 * d ≤ q ^ 4 * d ^ 4 := mul_le_mul hq34 hd14 (by linarith) (by positivity)
  have hqd : 0 ≤ q ^ 4 * d ^ 4 := by positivity
  calc (q + 1) * (d * (q + 1) ^ 2 + 1) ≤ (2 * q) * (5 * (d * q ^ 2)) := c
    _ = 10 * (q ^ 3 * d) := by ring
    _ ≤ 16 * (q ^ 4 * d ^ 4) := by linarith
    _ = (2 * (q * d)) ^ 4 := by ring

/-- Part 1 for no-repeat constructions. -/
theorem part1 {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
    (hs : 1 ≤ s) (hqs : (q : ℝ) * s < 2 ^ n) (H : Bits m → RoundTree n N M)
    (hH : IsConstruction H q d) (hNR : NoRepeat H) :
    rangeProb (s / 2 ^ n) H ≤
      ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
        (2 : ℝ) ^ ((m : ℝ) - M * (ell n q s / N) ^ d) := by
  classical
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hpt : ∀ ρ : PartialAssign n N,
      ((Finset.univ.filter fun y : Bits M => testOf H ρ y = true).card : ℝ) / 2 ^ M ≤
      ((2 : ℝ) ^ M)⁻¹ * ∑ x : Bits m, ∑ k ∈ Finset.range (q + 1), ((Y ρ (H x) k).card : ℝ) := by
    intro ρ
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Finset.univ.filter fun y : Bits M => testOf H ρ y = true) ⊆
        (Finset.univ : Finset (Bits m)).biUnion (fun x =>
          (Finset.range (q + 1)).biUnion (fun k => Y ρ (H x) k)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, testOf, decide_eq_true_eq] at hy
      obtain ⟨F, hF, x, hx⟩ := hy
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Y,
        Finset.mem_filter]
      exact ⟨x, critTotal ρ F (H x),
        Nat.lt_succ_of_le ((critTotal_le ρ F (H x)).trans (hH F x).1), F, hF, rfl, hx⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.univ : Finset (Bits m)).biUnion (fun x =>
          (Finset.range (q + 1)).biUnion (fun k => Y ρ (H x) k))).card ≤
        ∑ x : Bits m, ∑ k ∈ Finset.range (q + 1), (Y ρ (H x) k).card := by
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
    have h3 := h1.trans h2
    exact_mod_cast h3
  set E := (M : ℝ) - M * (ell n q s / N) ^ d with hE
  set P := ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) with hP
  have hcard : (Fintype.card (Bits m) : ℝ) = 2 ^ m := by simp [Bits]
  calc rangeProb (s / 2 ^ n) H
      ≤ expRho (s / 2 ^ n) (fun ρ : PartialAssign n N => ((2 : ℝ) ^ M)⁻¹ *
          ∑ x : Bits m, ∑ k ∈ Finset.range (q + 1), ((Y ρ (H x) k).card : ℝ)) :=
        exp_mono _ hp0 hp1 _ _ hpt
    _ = ((2 : ℝ) ^ M)⁻¹ * ∑ x : Bits m, expRho (s / 2 ^ n) (fun ρ : PartialAssign n N =>
          ∑ k ∈ Finset.range (q + 1), ((Y ρ (H x) k).card : ℝ)) := by
        rw [exp_cmul, exp_sum]
    _ ≤ ((2 : ℝ) ^ M)⁻¹ * ∑ _x : Bits m, P * (2 : ℝ) ^ E := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun x _ => DAG_sol hN q d hq hd s hs hqs H hH hNR x
    _ = P * (2 : ℝ) ^ ((m : ℝ) - M * (ell n q s / N) ^ d) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        have e1 : (2 : ℝ) ^ ((m : ℝ) - M * (ell n q s / N) ^ d) =
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-((M : ℝ) * (ell n q s / N) ^ d)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
        have e2 : (2 : ℝ) ^ E = (2 : ℝ) ^ M * (2 : ℝ) ^ (-((M : ℝ) * (ell n q s / N) ^ d)) := by
          rw [hE, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
        rw [e1, e2]
        have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
        field_simp

theorem run_testOf {n N m M : ℕ} (H H' : Bits m → RoundTree n N M)
    (h : ∀ (G : Bits n → Bits N) (x : Bits m), run G (H' x) = run G (H x)) (p : ℝ) :
    rangeProb p H' = rangeProb p H := by
  have e : testOf H' = testOf H := by
    funext ρ y
    unfold testOf
    congr 1
    apply propext
    constructor
    · rintro ⟨F, hF, x, hx⟩; exact ⟨F, hF, x, by rw [← h]; exact hx⟩
    · rintro ⟨F, hF, x, hx⟩; exact ⟨F, hF, x, by rw [h]; exact hx⟩
  unfold rangeProb
  rw [e]

end L1

open StretchDepth CQ DAG L1 in
theorem L1_four : ∀ (n N m M q d : ℕ) (s : ℝ) (H : Bits m → RoundTree n N M),
      n < N → 1 ≤ q → 1 ≤ d → 1 ≤ s → (q : ℝ) * s < 2 ^ n → IsConstruction H q d →
      rangeProb (s / 2 ^ n) H ≤
          ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
            (2 : ℝ) ^ ((m : ℝ) - M * (ell n q s / N) ^ d) ∧
        ∀ lam : ℝ,
          ((m : ℝ) + 4 * (1 + Real.logb 2 ((q : ℝ) * d)) + lam) * ((N : ℝ) / ell n q s) ^ d ≤ M →
          rangeProb (s / 2 ^ n) H ≤ (2 : ℝ) ^ (-lam) := by
  intro n N m M q d s H hN hq hd hs hqs hH
  obtain ⟨H', hH', hNR', hrun⟩ := SDN_sol H q d hH
  have h1 : rangeProb (s / 2 ^ n) H ≤
      ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
        (2 : ℝ) ^ ((m : ℝ) - M * (ell n q s / N) ^ d) := by
    rw [← run_testOf H H' hrun]
    exact part1 hN q d hq hd s hs hqs H' hH' hNR'
  refine ⟨h1, ?_⟩
  intro lam hlam
  obtain ⟨hl0, hln⟩ := KC1.ell_pos n q s hq hs hqs
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hl0 (hln.trans (by exact_mod_cast hN.le))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : (0 : ℝ) < (q : ℝ) * d := by positivity
  set L := Real.logb 2 ((q : ℝ) * d) with hL
  set X := (M : ℝ) * (ell n q s / N) ^ d with hX
  have hprod : ((N : ℝ) / ell n q s) ^ d * (ell n q s / N) ^ d = 1 := by
    rw [← mul_pow]
    have : (N : ℝ) / ell n q s * (ell n q s / N) = 1 := by field_simp
    rw [this, one_pow]
  have hpos : (0 : ℝ) ≤ (ell n q s / N) ^ d := by positivity
  have hX' : (m : ℝ) + 4 * (1 + L) + lam ≤ X := by
    have := mul_le_mul_of_nonneg_right hlam hpos
    rw [mul_assoc, hprod, mul_one] at this
    exact this
  have h2L : (2 : ℝ) ^ (1 + L) = 2 * ((q : ℝ) * d) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hL,
      Real.rpow_logb (by norm_num) (by norm_num) hqd]
  have h4 : (2 : ℝ) ^ (4 * (1 + L)) = (2 * ((q : ℝ) * d)) ^ 4 := by
    rw [show 4 * (1 + L) = (1 + L) + (1 + L) + (1 + L) + (1 + L) by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), h2L]
    ring
  have hpoly := poly_le q d hq' hd'
  have hexp : (2 : ℝ) ^ ((m : ℝ) - X) ≤ (2 : ℝ) ^ (-(4 * (1 + L))) * (2 : ℝ) ^ (-lam) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP0 : (0 : ℝ) ≤ ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) := by positivity
  have hlam0 : (0 : ℝ) < (2 : ℝ) ^ (-lam) := by positivity
  have hneg : (2 : ℝ) ^ (-(4 * (1 + L))) = ((2 * ((q : ℝ) * d)) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), h4]
  have hfin : ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
      (2 : ℝ) ^ (-(4 * (1 + L))) ≤ 1 := by
    rw [hneg, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hpoly
  calc rangeProb (s / 2 ^ n) H
      ≤ ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) * (2 : ℝ) ^ ((m : ℝ) - X) := h1
    _ ≤ ((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) *
          ((2 : ℝ) ^ (-(4 * (1 + L))) * (2 : ℝ) ^ (-lam)) :=
        mul_le_mul_of_nonneg_left hexp hP0
    _ = (((q : ℝ) + 1) * ((d : ℝ) * ((q : ℝ) + 1) ^ 2 + 1) * (2 : ℝ) ^ (-(4 * (1 + L)))) *
          (2 : ℝ) ^ (-lam) := by ring
    _ ≤ 1 * (2 : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_right hfin hlam0.le
    _ = (2 : ℝ) ^ (-lam) := one_mul _






namespace SDP
open StretchDepth

theorem card_bits (k : ℕ) : (Fintype.card (Bits k) : ℝ) = 2 ^ k := by
  simp [Bits, Fintype.card_fun]

theorem swap_update {n N : ℕ} (w : Bits n) (f : (Bits n → Bits N) → Bits N → ℝ) :
    ∑ G : Bits n → Bits N, ∑ z : Bits N, f (Function.update G w z) z =
      ∑ G : Bits n → Bits N, ∑ _u : Bits N, f G (G w) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Bits n → Bits N) × Bits N ≃ (Bits n → Bits N) × Bits N :=
    { toFun := fun p => (Function.update p.1 w p.2, p.1 w)
      invFun := fun p => (Function.update p.1 w p.2, p.1 w)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => by simp [e])

theorem rot3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem rot3' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end SDP

open StretchDepth in
theorem SDP_sol {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (Bits n → Bits N) → Finset (Bits n) → Bits N → ℝ) :
    avgPlanted p (fun G S _ z => F G S z) =
        (∑ z : Bits N, avgGS p fun G S => F G S z) / 2 ^ N ∧
      avgPlanted p (fun G S w z => F (Function.update G w z) S z) =
        (∑ w : Bits n, avgGS p fun G S => F G S (G w)) / 2 ^ n := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  unfold avgPlanted avgGS
  simp only [Finset.mul_sum, Finset.sum_div]
  constructor
  · calc _ = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), ∑ z : Bits N,
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits, Finset.mul_sum]
      _ = ∑ z : Bits N, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          exact SDP.rot3 _
      _ = _ := by
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp
  · calc _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ z : Bits N,
            setWeight p S * (F (Function.update G w z) S z / (2 ^ n * 2 ^ N)) /
              2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          exact Finset.sum_comm
      _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N,
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro S _
          apply Finset.sum_congr rfl; intro w _
          rw [SDP.swap_update w (fun G z => setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n))]
          apply Finset.sum_congr rfl; intro G _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits]
      _ = ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) :=
          SDP.rot3' _
      _ = _ := by
          apply Finset.sum_congr rfl; intro w _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp



namespace SDQ
open StretchDepth QAlgorithms

variable {n N m M : ℕ}

theorem run_update (F : Bits n → Bits N) (w : Bits n) (z : Bits N) (t : RoundTree n N M)
    (hw : w ∉ (queriesOf F t).flatten) : run (Function.update F w z) t = run F t := by
  induction t with
  | output y => rfl
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append, not_or] at hw
    have hans : (fun i : Fin ws.length => Function.update F w z (ws.get i)) =
        fun i => F (ws.get i) := by
      funext i
      have : ws.get i ≠ w := fun h => hw.1 (h ▸ List.get_mem ws i)
      rw [Function.update_of_ne this]
    simp only [run]
    rw [hans]
    exact ih _ hw.2

theorem eval_congr {ι κ α : Type*} (t : DecisionTree ι κ α) (x x' : ι → κ)
    (h : ∀ i ∈ pathQueries t x, x' i = x i) : t.eval x' = t.eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, List.mem_cons] at h
    simp only [DecisionTree.eval]
    rw [h i (Or.inl rfl)]
    exact ih _ (fun j hj => h j (Or.inr hj))

theorem part_a (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i := by
  intro i hi
  have hQ : ∀ s ∈ (match i with
      | Sum.inl w => ({w} : Finset (Bits n))
      | Sum.inr y =>
        if testOf H (freeOn G (insert w S)) y = true then
          (queriesOf (wit (freeOn G (insert w S)) y).2
            (H (wit (freeOn G (insert w S)) y).1)).flatten.toFinset
        else ∅), s ≠ w := by
    intro s hs hsw
    apply hw
    unfold Qset
    rw [Finset.mem_biUnion]
    exact ⟨i, List.mem_toFinset.mpr hi, hsw ▸ hs⟩
  rcases i with w' | y
  · have hne : w' ≠ w := hQ w' (Finset.mem_singleton_self _)
    simp only [oracle, Sum.elim_inl, Function.update_of_ne hne]
  · simp only [oracle, Sum.elim_inr, Sum.inr.injEq]
    -- ρ1 extends ρ+
    have hext : ∀ F : Bits n → Bits N, Extends F (freeOn (Function.update G w z) S) →
        Extends F (freeOn G (insert w S)) := by
      intro F hF w' a ha
      unfold freeOn at ha
      by_cases h1 : w' ∈ insert w S
      · rw [if_pos h1] at ha; cases ha
      · rw [if_neg h1] at ha
        have hw' : w' ≠ w := fun h => h1 (h ▸ Finset.mem_insert_self _ _)
        have hS : w' ∉ S := fun h => h1 (Finset.mem_insert_of_mem h)
        apply hF w' a
        unfold freeOn
        rw [if_neg hS, Function.update_of_ne hw']
        exact ha
    have hT : testOf H (freeOn (Function.update G w z) S) y =
        testOf H (freeOn G (insert w S)) y := by
      classical
      by_cases hTp : testOf H (freeOn G (insert w S)) y = true
      · rw [hTp]
        obtain ⟨hF0, hrun⟩ := hwit _ _ hTp
        set F0 := (wit (freeOn G (insert w S)) y).2
        set x0 := (wit (freeOn G (insert w S)) y).1
        have hnq : w ∉ (queriesOf F0 (H x0)).flatten := by
          intro hmem
          have := hQ w (by simp only [hTp, if_true]; exact List.mem_toFinset.mpr hmem)
          exact this rfl
        unfold testOf
        rw [decide_eq_true_iff]
        refine ⟨Function.update F0 w z, ?_, x0, by rw [run_update F0 w z _ hnq]; exact hrun⟩
        intro w' a ha
        unfold freeOn at ha
        by_cases hS : w' ∈ S
        · rw [if_pos hS] at ha; cases ha
        · rw [if_neg hS] at ha
          by_cases hww : w' = w
          · subst hww
            rw [Function.update_self] at ha
            rw [Function.update_self]; exact Option.some.inj ha
          · rw [Function.update_of_ne hww] at ha ⊢
            apply hF0 w' a
            unfold freeOn
            have : w' ∉ insert w S := by
              rw [Finset.mem_insert, not_or]; exact ⟨hww, hS⟩
            rw [if_neg this]; exact ha
      · have hf : testOf H (freeOn G (insert w S)) y = false := by simpa using hTp
        rw [hf]
        unfold testOf at hf ⊢
        rw [decide_eq_false_iff_not] at hf ⊢
        rintro ⟨F, hF, x, hx⟩
        exact hf ⟨F, hext F hF, x, hx⟩
    rw [hT]

end SDQ

open StretchDepth QAlgorithms in
theorem SDQ_sol {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i) ∧
      (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i) ∧
      t.eval (oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) ∧
      t.eval (oracle G (testOf H (freeOn G S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) := by
  have ha := SDQ.part_a H wit hwit t G S w z hw
  have hb : ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
      oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i := by
    have := SDQ.part_a H wit hwit t G S w (G w) hw
    simpa only [Function.update_eq_self] using this
  exact ⟨ha, hb, SDQ.eval_congr t _ _ ha, SDQ.eval_congr t _ _ hb⟩



namespace PMQ
open StretchDepth QAlgorithms

theorem pathQueries_length {ι κ α : Type*} (t : DecisionTree ι κ α) (x : ι → κ) :
    (pathQueries t x).length = t.queries x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, DecisionTree.queries, List.length_cons, ih]; omega

theorem card_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (t : QProc n N M)
    (qR qH : ℕ)
    (hR : ∀ (G : Bits n → Bits N) (T : Bits M → Bool), t.queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (G : Bits n → Bits N) (Splus : Finset (Bits n)) :
    (Qset H wit t G Splus).card ≤ qR * (1 + qH) := by
  unfold Qset
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1 + qH) (fun q _ => ?_)).trans ?_
  · rcases q with w | y
    · simp
    · dsimp only
      split_ifs
      · refine (List.toFinset_card_le _).trans ?_
        have := hH (wit (freeOn G Splus) y).2 (wit (freeOn G Splus) y).1
        unfold numQueries at this; omega
      · simp
  · rw [Finset.sum_const, smul_eq_mul]
    have h1 := List.toFinset_card_le (pathQueries t (oracle G (testOf H (freeOn G Splus))))
    rw [pathQueries_length] at h1
    have h2 := hR G (testOf H (freeOn G Splus))
    exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem wt_insert {n : ℕ} (p : ℝ) (w : Bits n) (t : Finset (Bits n)) (hw : w ∉ t) :
    p * setWeight p t = (1 - p) * setWeight p (insert w t) := by
  unfold setWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [if_neg hw, if_pos (Finset.mem_insert_self w t)]
  have : ∏ x ∈ Finset.univ.erase w, (if x ∈ t then p else 1 - p) =
      ∏ x ∈ Finset.univ.erase w, (if x ∈ insert w t then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hx, false_or]
  rw [this]; ring

theorem wt_nonneg {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Bits n)) :
    0 ≤ setWeight p S := by
  unfold setWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

theorem wt_sum {n : ℕ} (p : ℝ) : ∑ S : Finset (Bits n), setWeight p S = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Bits n => p) (fun _ => 1 - p) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold setWeight
  rw [Finset.prod_ite]
  congr 2
  · ext x; simp
  · ext x; simp

theorem planted_sum {n : ℕ} (p : ℝ) (w : Bits n) (h : Finset (Bits n) → ℝ) :
    p * ∑ S : Finset (Bits n), setWeight p S * h (insert w S) =
      ∑ S : Finset (Bits n), setWeight p S * (if w ∈ S then h S else 0) := by
  have hu : (Finset.univ : Finset (Finset (Bits n))) =
      (insert w (Finset.univ.erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  have hw : w ∉ Finset.univ.erase w := Finset.notMem_erase w _
  rw [hu, Finset.sum_powerset_insert hw, Finset.sum_powerset_insert hw, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hnt : ∀ t ∈ (Finset.univ.erase w).powerset, w ∉ t :=
    fun t ht hwt => hw (Finset.mem_powerset.1 ht hwt)
  rw [Finset.sum_congr rfl (fun t ht => show setWeight p t * (if w ∈ t then h t else 0) = 0 by
      rw [if_neg (hnt t ht), mul_zero]), Finset.sum_const_zero, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.insert_idem, if_pos (Finset.mem_insert_self w t)]
  have := wt_insert p w t (hnt t ht)
  linear_combination h (insert w t) * this

theorem card_fun_real {n N : ℕ} :
    ((Fintype.card (Bits n → Bits N) : ℕ) : ℝ) = 2 ^ (N * 2 ^ n) := by
  simp [Bits, pow_mul]

theorem inner_bound {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (K : ℕ)
    (Q : Finset (Bits n) → Finset (Bits n)) (hK : ∀ U, (Q U).card ≤ K) :
    p * ∑ w : Bits n, ∑ S : Finset (Bits n),
      setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0) ≤ K := by
  classical
  rw [Finset.mul_sum]
  calc ∑ w : Bits n, p * ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0)
      = ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        exact planted_sum p w (fun U => if w ∈ Q U then (1 : ℝ) else 0)
    _ = ∑ S : Finset (Bits n), setWeight p S *
        ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Bits n), setWeight p S * (K : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p hp0.le hp1 S)
        calc ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0)
            ≤ ∑ w : Bits n, (if w ∈ Q S then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs <;> norm_num
          _ = ((Q S).card : ℝ) := by
              rw [Finset.sum_boole]; congr 2; ext x; simp
          _ ≤ K := by exact_mod_cast hK S
    _ = K := by rw [← Finset.sum_mul, wt_sum, one_mul]

theorem main_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N))
    (f : Bits N → QProc n N M) (K : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : ∀ (G : Bits n → Bits N) (U : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G U).card ≤ K) :
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      K / (p * 2 ^ n) := by
  unfold probPlanted avgPlanted avgGS
  have hc : (0 : ℝ) < 2 ^ (N * 2 ^ n) := by positivity
  have hD : (0 : ℝ) < 2 ^ n * 2 ^ N := by positivity
  have hG : ∀ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
    intro G
    have hz : ∀ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ K / p := by
      intro z
      rw [le_div_iff₀ hp0, mul_comm]
      exact inner_bound p hp0 hp1 K (fun U => Qset H wit (f z) G U) (fun U => hK G U z)
    have hsum : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) =
        ∑ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
          setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    have hle : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ 2 ^ N * (K / p) := by
      rw [hsum]
      refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
      rw [this]
    calc ∑ S : Finset (Bits n), setWeight p S *
          ((∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n)
        = (∑ S : Finset (Bits n), setWeight p S *
          (∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0)) /
            (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ ≤ 2 ^ N * (K / p) / (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hD.le) hc.le
      _ = K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
          congr 1
          rw [div_eq_div_iff hD.ne' (by positivity)]
          field_simp
  have hfin : ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) := by
    refine (Finset.sum_le_sum fun G _ => hG G).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_real]
    rw [mul_div_cancel₀ _ hc.ne']
  beta_reduce
  convert hfin

end PMQ

open StretchDepth PMQ in
theorem PMQ_sol {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (f : Bits N → QProc n N M) (qR qH : ℕ)
    (hR : ∀ (z : Bits N) (G : Bits n → Bits N) (T : Bits M → Bool),
      (f z).queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ (G : Bits n → Bits N) (Splus : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G Splus).card ≤ qR * (1 + qH)) ∧
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      Real.exp (-(p * 2 ^ n) / 8) + 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) := by
  have hcard : ∀ (G : StretchDepth.Bits n → StretchDepth.Bits N)
      (Splus : Finset (StretchDepth.Bits n)) (z : StretchDepth.Bits N),
      (StretchDepth.Qset H wit (f z) G Splus).card ≤ qR * (1 + qH) :=
    fun G Splus z => card_bound H wit (f z) qR qH (hR z) hH G Splus
  refine ⟨hcard, ?_⟩
  have hb := main_bound H wit f (qR * (1 + qH)) p hp0 hp1 hcard
  have hpos : (0 : ℝ) < p * 2 ^ n := by positivity
  have hK0 : (0 : ℝ) ≤ ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by positivity
  have he := Real.exp_pos (-(p * 2 ^ n) / 8)
  have h2 : 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) =
      2 * (((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n)) := by
    push_cast; ring
  rw [h2]; linarith

namespace CB
open StretchDepth QAlgorithms

theorem rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem avgGS_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Bits n → Bits N) → Finset (Bits n) → ℝ) (h : ∀ G S, f G S ≤ g G S) :
    avgGS p f ≤ avgGS p g := by
  unfold avgGS
  refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun S _ => ?_
  have := PMQ.wt_nonneg p hp0 hp1 S
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h G S) this) (by positivity)

theorem avgGS_sub {n N : ℕ} (p : ℝ) (f g : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => f G S - g G S) = avgGS p f - avgGS p g := by
  unfold avgGS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem avgGS_finsum {n N : ℕ} {ι : Type*} [Fintype ι] (p : ℝ) (a : ι → ℝ)
    (f : ι → (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => ∑ i, a i * f i G S) = ∑ i, a i * avgGS p (f i) := by
  unfold avgGS
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [rot]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun G _ =>
    Finset.sum_congr rfl fun S _ => ?_
  ring

theorem avgGS_sum_div {n N : ℕ} {ι : Type*} [Fintype ι] (p : ℝ) (c : ℝ)
    (f : ι → (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => (∑ i, f i G S) / c) = (∑ i, avgGS p (f i)) / c := by
  have h1 : (fun G S => (∑ i, f i G S) / c) = fun G S => ∑ i, (1 / c) * f i G S := by
    funext G S; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h1, avgGS_finsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem avgGS_const_mul {n N : ℕ} (p : ℝ) (a : ℝ)
    (f : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => a * f G S) = a * avgGS p f := by
  have := avgGS_finsum (ι := Unit) p (fun _ => a) (fun _ => f)
  simpa using this

theorem avgGS_one {n N : ℕ} (p : ℝ) :
    avgGS p (fun (_ : Bits n → Bits N) (_ : Finset (Bits n)) => (1 : ℝ)) = 1 := by
  unfold avgGS
  have hc : (0 : ℝ) < 2 ^ (N * 2 ^ n) := by positivity
  simp only [mul_one]
  rw [Finset.sum_congr rfl fun G _ => (Finset.sum_div _ _ _).symm]
  simp only [PMQ.wt_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PMQ.card_fun_real]
  field_simp

theorem avgPlanted_sub {n N : ℕ} (p : ℝ)
    (X Y : (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ) :
    avgPlanted p (fun G S w z => X G S w z - Y G S w z) = avgPlanted p X - avgPlanted p Y := by
  unfold avgPlanted
  rw [← avgGS_sub]
  congr 1
  funext G S
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_sub_distrib]

theorem avgPlanted_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ)
    (h : ∀ G S w z, X G S w z ≤ Y G S w z) : avgPlanted p X ≤ avgPlanted p Y := by
  unfold avgPlanted
  refine avgGS_mono p hp0 hp1 _ _ fun G S => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun z _ => h G S w z

theorem avgPlanted_fin {n N : ℕ} {Φ : Type*} [Fintype Φ] (p : ℝ) (a : Φ → ℝ)
    (X : Φ → (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ) :
    avgPlanted p (fun G S w z => ∑ φ, a φ * X φ G S w z) =
      ∑ φ, a φ * avgPlanted p (X φ) := by
  unfold avgPlanted
  rw [← avgGS_finsum]
  congr 1
  funext G S
  rw [rot]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]

theorem map_fin {Φ : Type*} [Fintype Φ] (P : PMF Φ) (π : Φ → Bool) :
    ((P.map π) true).toReal = ∑ φ, (P φ).toReal * (if π φ = true then (1 : ℝ) else 0) := by
  rw [PMF.map_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun φ _ => ?_
    rcases Bool.eq_false_or_eq_true (π φ) with h | h <;> simp [h]
  · intro φ _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

theorem toReal_sum_one {Φ : Type*} [Fintype Φ] (P : PMF Φ) : ∑ φ, (P φ).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun φ _ => PMF.apply_ne_top _ _),
    ← tsum_fintype (L := .unconditional _), P.tsum_coe, ENNReal.toReal_one]

theorem pmf_diff {α : Type*} (R : PMF α) (e1 e2 c : α → Bool)
    (h : ∀ a, c a = false → e1 a = e2 a) :
    ((R.map e1) true).toReal - ((R.map e2) true).toReal ≤ ((R.map c) true).toReal := by
  have hle : (R.map e1) true ≤ (R.map e2) true + (R.map c) true := by
    simp only [PMF.map_apply]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rcases Bool.eq_false_or_eq_true (c a) with hc | hc
    · rcases Bool.eq_false_or_eq_true (e1 a) with he | he <;> simp [hc, he]
    · have := h a hc
      rcases Bool.eq_false_or_eq_true (e1 a) with he | he <;> simp [hc, he, ← this]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
    PMF.apply_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h2
  linarith

theorem exp_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (R : PMF (Bits N → QProc n N M)) (qR qH : ℕ) (hR : WithinQueries R qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    avgGS p (fun G S => SAdv R G (testOf H (freeOn G S))) ≤
      ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
  classical
  let F : (Bits n → Bits N) → Finset (Bits n) → Bits N → ℝ :=
    fun G S z => acceptProb R G (testOf H (freeOn G S)) z
  have hsplit : avgGS p (fun G S => SAdv R G (testOf H (freeOn G S))) =
      (∑ w : Bits n, avgGS p (fun G S => F G S (G w))) / 2 ^ n -
        (∑ z : Bits N, avgGS p (fun G S => F G S z)) / 2 ^ N := by
    unfold SAdv
    rw [avgGS_sub]
    rw [avgGS_sum_div p (2 ^ n) (fun w G S => F G S (G w)),
      avgGS_sum_div p (2 ^ N) (fun z G S => F G S z)]
  obtain ⟨h1, h2⟩ := SDP_sol p hp0.le hp1 F
  rw [hsplit, ← h1, ← h2, ← avgPlanted_sub]
  letI : Fintype (Bits n → Bits N → Bool) := Pi.instFintype
  letI : Fintype (Finset (Bits n) → Bits n → Bits N → Bool) := Pi.instFintype
  letI : Fintype ((Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → Bool) :=
    Pi.instFintype
  let g : (Bits N → QProc n N M) →
      ((Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → Bool) :=
    fun f G S w z => decide (w ∈ Qset H wit (f z) G (insert w S))
  have hK : ∀ φ ∈ (R.map g).support,
      avgPlanted p (fun G S w z => if φ G S w z = true then (1 : ℝ) else 0) ≤
        ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
    intro φ hφ
    rw [PMF.mem_support_map_iff] at hφ
    obtain ⟨f, hf, rfl⟩ := hφ
    have hcard : ∀ (G : Bits n → Bits N) (U : Finset (Bits n)) (z : Bits N),
        (Qset H wit (f z) G U).card ≤ qR * (1 + qH) := fun G U z =>
      PMQ.card_bound H wit (f z) qR qH (fun G T => hR f hf z G T) hH G U
    have hb := PMQ.main_bound H wit f (qR * (1 + qH)) p hp0 hp1 hcard
    refine le_of_eq_of_le ?_ hb
    unfold probPlanted
    congr 1
    funext G S w z
    by_cases h : w ∈ Qset H wit (f z) G (insert w S) <;> simp [g, h]
  calc avgPlanted p (fun G S w z => F (Function.update G w z) S z - F G S z)
      ≤ avgPlanted p (fun G S w z =>
          ((R.map fun f => g f G S w z) true).toReal) := by
        refine avgPlanted_mono p hp0.le hp1 _ _ fun G S w z => ?_
        refine pmf_diff R _ _ (fun f => g f G S w z) fun f hc => ?_
        have hw : w ∉ Qset H wit (f z) G (insert w S) := by
          simpa [g] using hc
        obtain ⟨-, -, e1, e2⟩ := SDQ_sol H wit hwit (f z) G S w z hw
        exact e1.trans e2.symm
    _ = avgPlanted p (fun G S w z => ∑ φ, ((R.map g) φ).toReal *
          (if φ G S w z = true then (1 : ℝ) else 0)) := by
        congr 1
        funext G S w z
        rw [← map_fin, PMF.map_comp]
        rfl
    _ = ∑ φ, ((R.map g) φ).toReal *
          avgPlanted p (fun G S w z => if φ G S w z = true then (1 : ℝ) else 0) :=
        avgPlanted_fin p _ _
    _ ≤ ∑ φ, ((R.map g) φ).toReal * (((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n)) := by
        refine Finset.sum_le_sum fun φ _ => ?_
        by_cases h0 : (R.map g) φ = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hK φ ((PMF.mem_support_iff _ _).2 h0))
            ENNReal.toReal_nonneg
    _ = ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
        rw [← Finset.sum_mul, toReal_sum_one, one_mul]

theorem markov {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (X : (Bits n → Bits N) → Finset (Bits n) → ℝ) (hX : ∀ G S, 0 ≤ X G S) :
    ε * probGS p (fun G S => ε ≤ X G S) ≤ avgGS p X := by
  unfold probGS
  rw [← avgGS_const_mul]
  refine avgGS_mono p hp0 hp1 _ _ fun G S => ?_
  split_ifs with h
  · linarith
  · simpa using hX G S

theorem compl {n N : ℕ} (p : ℝ) (ε : ℝ) (X : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    probGS p (fun G S => X G S < ε) = 1 - probGS p (fun G S => ε ≤ X G S) := by
  classical
  unfold probGS
  calc avgGS p (fun G S => if X G S < ε then (1 : ℝ) else 0)
      = avgGS p (fun G S => 1 - if ε ≤ X G S then (1 : ℝ) else 0) := by
        congr 1
        funext G S
        by_cases h : X G S < ε
        · rw [if_pos h, if_neg (not_le.2 h)]; ring
        · rw [if_neg h, if_pos (not_lt.1 h)]; ring
    _ = 1 - avgGS p (fun G S => if ε ≤ X G S then (1 : ℝ) else 0) := by
        rw [avgGS_sub p (fun _ _ => 1), avgGS_one]

end CB

open StretchDepth CB in
theorem CB_sol :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N m M qR qH : ℕ) (ε s : ℝ) (H : Bits m → RoundTree n N M)
      (R : PMF (Bits N → QProc n N M)),
      n < N → m < M → 1 ≤ qR → 1 ≤ qH → 0 < ε → ε ≤ 1 →
      C * ((max qR qH : ℕ) : ℝ) ^ 2 / ε ≤ s → s / 2 ^ n ≤ 1 →
      WithinQueries R qR → (∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH) →
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), 0 ≤ SAdv R G T) →
      1 / 2 < probGS (s / 2 ^ n) (fun G S => SAdv R G (testOf H (freeOn G S)) < ε) := by
  refine ⟨16, by norm_num, ?_⟩
  intro n N m M qR qH ε s H R _ _ hqR hqH hε0 _ hs hp1 hR hH hS
  classical
  let wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N) := fun ρ y =>
    if h : ∃ F : Bits n → Bits N, Extends F ρ ∧ ∃ x, run F (H x) = y then
      (Classical.choose (Classical.choose_spec h).2, Classical.choose h)
    else default
  have hwit : IsWitness H wit := by
    intro ρ y hy
    have h : ∃ F : Bits n → Bits N, Extends F ρ ∧ ∃ x, run F (H x) = y := by
      unfold testOf at hy; exact of_decide_eq_true hy
    simp only [wit, dif_pos h]
    exact ⟨(Classical.choose_spec h).1, Classical.choose_spec (Classical.choose_spec h).2⟩
  have hq1 : (1 : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by
    exact_mod_cast le_trans hqR (le_max_left qR qH)
  have hqR' : (qR : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by exact_mod_cast le_max_left qR qH
  have hqH' : (qH : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by exact_mod_cast le_max_right qR qH
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hp0 : 0 < s / 2 ^ n := by positivity
  have hE := exp_bound H wit hwit R qR qH hR hH (s / 2 ^ n) hp0 hp1
  have hps : s / 2 ^ n * 2 ^ n = s := div_mul_cancel₀ s (by positivity)
  rw [hps] at hE
  have h16 : 16 * ((max qR qH : ℕ) : ℝ) ^ 2 ≤ ε * s := by
    rw [div_le_iff₀ hε0] at hs; linarith
  have hK : 8 * ((qR * (1 + qH) : ℕ) : ℝ) ≤ ε * s := by
    push_cast
    have : (qR : ℝ) * (1 + qH) ≤ ((max qR qH : ℕ) : ℝ) * (1 + ((max qR qH : ℕ) : ℝ)) :=
      mul_le_mul hqR' (by linarith) (by positivity) (by linarith)
    nlinarith
  have hE2 : avgGS (s / 2 ^ n) (fun G S => SAdv R G (testOf H (freeOn G S))) ≤ ε / 8 := by
    refine hE.trans ?_
    rw [div_le_iff₀ hs0]; linarith
  have hM := markov (s / 2 ^ n) hp0.le hp1 ε hε0
    (fun G S => SAdv R G (testOf H (freeOn G S))) (fun G S => hS G _)
  rw [CB.compl]
  have : probGS (s / 2 ^ n) (fun G S => ε ≤ SAdv R G (testOf H (freeOn G S))) ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hε0
    linarith
  linarith


namespace CA
open StretchDepth CQ

open Classical in
theorem ext_card {n N : ℕ} (ρ : PartialAssign n N) :
    ((Finset.univ.filter fun G : Bits n → Bits N => Extends G ρ).card : ℝ) =
      ((2 : ℝ) ^ N) ^ (KC2.fr ρ).card := by
  classical
  have e : (Finset.univ.filter fun G : Bits n → Bits N => Extends G ρ) =
      Fintype.piFinset (fun w => (ρ w).elim (Finset.univ : Finset (Bits N)) (fun z => {z})) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h w
      cases hρ : ρ w with
      | none => simp
      | some z => simp [h w z hρ]
    · intro h w z hz
      have := h w
      rw [hz] at this
      simpa using this
  rw [e, Fintype.card_piFinset]
  have h1 : ∀ w : Bits n, ((ρ w).elim (Finset.univ : Finset (Bits N)) (fun z => {z})).card =
      if ρ w = none then 2 ^ N else 1 := by
    intro w
    cases hρ : ρ w with
    | none => simp [Bits]
    | some z => simp
  rw [Finset.prod_congr rfl fun w _ => h1 w, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  push_cast
  rfl

/-- sampling equivalence: `freeOn G S` for uniform `G` and `p`-random `S` is `R_p`. -/
theorem samp {n N : ℕ} (p : ℝ) (f : PartialAssign n N → ℝ) :
    avgGS p (fun G S => f (freeOn G S)) = expRho p f := by
  classical
  have hK : (2 : ℝ) ^ (N * 2 ^ n) = ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) := by
    rw [← pow_mul]; congr 2; simp [Bits]
  have hc : (0 : ℝ) < 2 ^ N := by positivity
  unfold avgGS expRho
  rw [hK]
  have hG : ∀ G : Bits n → Bits N,
      ∑ S : Finset (Bits n), setWeight p S * f (freeOn G S) /
          ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) =
        ∑ ρ : PartialAssign n N, (if Extends G ρ then
          restrWeight p ρ * f ρ / ((2 : ℝ) ^ N) ^ (KC2.fr ρ).card else 0) := by
    intro G
    rw [KC2.reindex G (fun ρ => restrWeight p ρ * f ρ / ((2 : ℝ) ^ N) ^ (KC2.fr ρ).card)]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfr : KC2.fr (freeOn G S) = S := by ext w; simp [KC2.fr, freeOn]
    have hS : S.card ≤ Fintype.card (Bits n) := Finset.card_le_univ S
    rw [hfr, ← KC2.rw_freeOn p G S]
    have e : ((2 : ℝ) ^ N) ^ Fintype.card (Bits n) =
        ((2 : ℝ) ^ N) ^ (Fintype.card (Bits n) - S.card) * ((2 : ℝ) ^ N) ^ S.card := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    field_simp
  rw [Finset.sum_congr rfl fun G _ => hG G, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ext_card]
  field_simp

theorem probGS_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E1 E2 : (Bits n → Bits N) → Finset (Bits n) → Prop) (h : ∀ G S, E1 G S → E2 G S) :
    probGS p E1 ≤ probGS p E2 := by
  classical
  unfold probGS
  refine CB.avgGS_mono p hp0 hp1 _ _ fun G S => ?_
  by_cases h1 : E1 G S
  · rw [if_pos h1, if_pos (h G S h1)]
  · rw [if_neg h1]; split_ifs <;> norm_num

theorem extends_freeOn {n N : ℕ} (G : Bits n → Bits N) (S : Finset (Bits n)) :
    Extends G (freeOn G S) := by
  intro w z h
  unfold freeOn at h
  split_ifs at h
  exact Option.some.inj h

end CA

open StretchDepth CQ CA in
theorem CA_sol :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N m M q d : ℕ) (s : ℝ) (H : Bits m → RoundTree n N M),
      n < N → m < M → 1 ≤ q → 1 ≤ d → 1 ≤ s → (q : ℝ) * s < 2 ^ n → IsConstruction H q d →
      ((m : ℝ) + C * (1 + Real.logb 2 ((q : ℝ) * d))) * ((N : ℝ) / ell n q s) ^ d ≤ M →
      1 / 2 < probGS (s / 2 ^ n) (fun G S => 9 / 10 ≤ advH H G (testOf H (freeOn G S))) := by
  classical
  refine ⟨9, by norm_num, ?_⟩
  intro n N m M q d s H hN _hmM hq hd hs hqs hH hM
  obtain ⟨hl0, hln⟩ := KC1.ell_pos n q s hq hs hqs
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hL : 0 ≤ Real.logb 2 ((q : ℝ) * d) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hR : (0 : ℝ) ≤ ((N : ℝ) / ell n q s) ^ d :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg N) hl0.le) d
  have hM' : ((m : ℝ) + 4 * (1 + Real.logb 2 ((q : ℝ) * d)) + 5) * ((N : ℝ) / ell n q s) ^ d
      ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hR) hM
    linarith
  have hrp := (L1_four n N m M q d s H hN hq hd hs hqs hH).2 5 hM'
  have h25 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg (by norm_num), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [h25] at hrp
  set X : (Bits n → Bits N) → Finset (Bits n) → ℝ := fun G S =>
    ((Finset.univ.filter fun y : Bits M => testOf H (freeOn G S) y = true).card : ℝ) / 2 ^ M
    with hXdef
  have havg : avgGS (s / 2 ^ n) X = rangeProb (s / 2 ^ n) H :=
    samp (s / 2 ^ n) (fun ρ =>
      ((Finset.univ.filter fun y : Bits M => testOf H ρ y = true).card : ℝ) / 2 ^ M)
  have hX0 : ∀ G S, 0 ≤ X G S := fun G S => by simp only [hXdef]; positivity
  have hmk := CB.markov (s / 2 ^ n) hp0 hp1 (1 / 10) (by norm_num) X hX0
  rw [havg] at hmk
  have hcompl := CB.compl (s / 2 ^ n) (1 / 10) X
  have hmono := probGS_mono (s / 2 ^ n) hp0 hp1 (fun G S => X G S < 1 / 10)
    (fun G S => 9 / 10 ≤ advH H G (testOf H (freeOn G S))) (by
      intro G S hlt
      have hall : (Finset.univ.filter fun x : Bits m =>
          testOf H (freeOn G S) (run G (H x)) = true) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, testOf,
          decide_eq_true_eq]
        exact ⟨G, extends_freeOn G S, x, rfl⟩
      have hcard : ((Finset.univ : Finset (Bits m)).card : ℝ) = 2 ^ m := by
        simp [Bits]
      unfold advH
      rw [hall, hcard, div_self (by positivity)]
      have hlt' : ((Finset.univ.filter fun y : Bits M =>
          testOf H (freeOn G S) y = true).card : ℝ) / 2 ^ M < 1 / 10 := hlt
      have := le_abs_self (1 - ((Finset.univ.filter fun y : Bits M =>
          testOf H (freeOn G S) y = true).card : ℝ) / 2 ^ M)
      linarith)
  linarith



namespace L3
open StretchDepth QAlgorithms

def tbind {ι κ α β : Type*} : DecisionTree ι κ α → (α → DecisionTree ι κ β) → DecisionTree ι κ β
  | .leaf a, k => k a
  | .node i next, k => .node i (fun c => tbind (next c) k)

theorem eval_tbind {ι κ α β : Type*} (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β)
    (x : ι → κ) : (tbind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih => exact ih (x i)

theorem queries_tbind {ι κ α β : Type*} (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β)
    (x : ι → κ) : (tbind t k).queries x = t.queries x + (k (t.eval x)).queries x := by
  induction t with
  | leaf a => simp [tbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [tbind, DecisionTree.queries, DecisionTree.eval, ih]; omega

theorem oracle_inl {n N M : ℕ} (G : Bits n → Bits N) (T : Bits M → Bool) (w : Bits n) :
    oracle G T (Sum.inl w) = Sum.inl (G w) := rfl

/-- Query `G` at `w` and continue with the answer. -/
def gQuery {n N M : ℕ} (w : Bits n) (k : Bits N → QProc n N M) : QProc n N M :=
  .node (Sum.inl w) (fun a => match a with
    | Sum.inl g => k g
    | Sum.inr _ => .leaf false)

/-- The procedure `R̃`: with the coin `b`, either `[R(z) = R(G(w))]` or `[R(z) ≠ R(u)]`. -/
def comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N) (f1 f2 : Bits N → QProc n N M) :
    Bits N → QProc n N M :=
  fun z => tbind (f1 z) (fun c1 =>
    if b then gQuery w (fun g => tbind (f2 g) (fun c2 => .leaf (c1 == c2)))
    else tbind (f2 u) (fun c3 => .leaf (c1 != c3)))

theorem eval_comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N) (f1 f2 : Bits N → QProc n N M)
    (G : Bits n → Bits N) (T : Bits M → Bool) (z : Bits N) :
    (comb b w u f1 f2 z).eval (oracle G T) =
      if b then ((f1 z).eval (oracle G T) == (f2 (G w)).eval (oracle G T))
      else ((f1 z).eval (oracle G T) != (f2 u).eval (oracle G T)) := by
  unfold comb
  rw [eval_tbind]
  cases b
  · simp [eval_tbind, DecisionTree.eval]
  · simp [gQuery, eval_tbind, DecisionTree.eval, oracle_inl]

theorem queries_comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N)
    (f1 f2 : Bits N → QProc n N M) (G : Bits n → Bits N) (T : Bits M → Bool) (z : Bits N)
    (q : ℕ) (h1 : ∀ z, (f1 z).queries (oracle G T) ≤ q)
    (h2 : ∀ z, (f2 z).queries (oracle G T) ≤ q) :
    (comb b w u f1 f2 z).queries (oracle G T) ≤ 3 * q + 1 := by
  unfold comb
  rw [queries_tbind]
  have a1 := h1 z
  cases b
  · simp only [Bool.false_eq_true, if_false, queries_tbind, DecisionTree.queries]
    have := h2 u; omega
  · simp only [if_true, gQuery, DecisionTree.queries, oracle_inl, queries_tbind]
    have := h2 (G w); omega

noncomputable def Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) : PMF (Bits N → QProc n N M) :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (PMF.uniformOfFintype (Bits n)).bind fun w =>
      (PMF.uniformOfFintype (Bits N)).bind fun u =>
        R.bind fun f1 => R.bind fun f2 => PMF.pure (comb b w u f1 f2)

theorem within_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (q : ℕ) (hq : WithinQueries R q) :
    WithinQueries (Rt R) (3 * q + 1) := by
  intro f hf z G T
  simp only [Rt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
  obtain ⟨b, -, w, -, u, -, f1, hf1, f2, hf2, rfl⟩ := hf
  exact queries_comb b w u f1 f2 G T z q (fun z => hq f1 hf1 z G T) (fun z => hq f2 hf2 z G T)

theorem bool_false (P : PMF Bool) : (P false).toReal = 1 - (P true).toReal := by
  have h := P.tsum_coe
  rw [tsum_fintype (L := .unconditional _), Fintype.sum_bool] at h
  have ht := P.apply_ne_top true
  have hf := P.apply_ne_top false
  have : (P true).toReal + (P false).toReal = 1 := by
    rw [← ENNReal.toReal_add ht hf, h, ENNReal.toReal_one]
  linarith

theorem bind_unif {α : Type*} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((PMF.uniformOfFintype α).bind f) true).toReal =
      (∑ a, (f a true).toReal) / Fintype.card α := by
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro a _
    exact ENNReal.mul_ne_top (by simp [PMF.uniformOfFintype_apply]) (PMF.apply_ne_top _ _)

theorem pair_toReal (P Q : PMF Bool) (op : Bool → Bool → Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (op c1 c2)) true).toReal =
      ∑ c1 : Bool, ∑ c2 : Bool,
        (P c1).toReal * ((Q c2).toReal * (if op c1 c2 = true then (1 : ℝ) else 0)) := by
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [ENNReal.toReal_mul, PMF.pure_apply]
      by_cases h : op c1 c2 = true
      · rw [if_pos h.symm, if_pos h]; simp
      · rw [if_neg (Ne.symm h), if_neg h]; simp
    · intro c2 _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro c1 _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem eq_toReal (P Q : PMF Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (c1 == c2)) true).toReal =
      (P true).toReal * (Q true).toReal + (1 - (P true).toReal) * (1 - (Q true).toReal) := by
  rw [pair_toReal, ← bool_false P, ← bool_false Q]
  simp

theorem ne_toReal (P Q : PMF Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (c1 != c2)) true).toReal =
      (P true).toReal * (1 - (Q true).toReal) + (1 - (P true).toReal) * (Q true).toReal := by
  rw [pair_toReal, ← bool_false P, ← bool_false Q]
  simp

theorem bind_bind_map {α : Type*} (R : PMF α) (e1 e2 : α → Bool) (op : Bool → Bool → Bool) :
    (R.bind fun f1 => R.bind fun f2 => PMF.pure (op (e1 f1) (e2 f2))) =
      (R.map e1).bind fun c1 => (R.map e2).bind fun c2 => PMF.pure (op c1 c2) := by
  rw [PMF.bind_map]
  congr 1
  funext f1
  rw [Function.comp_apply, PMF.bind_map]
  rfl

theorem inner_eq {α : Type*} (R : PMF α) (e1 e2 : α → Bool) :
    ((R.bind fun f1 => R.bind fun f2 => PMF.pure (e1 f1 == e2 f2)) true).toReal =
      ((R.map e1) true).toReal * ((R.map e2) true).toReal +
        (1 - ((R.map e1) true).toReal) * (1 - ((R.map e2) true).toReal) := by
  rw [bind_bind_map R e1 e2 (fun a b => a == b), eq_toReal]

theorem inner_ne {α : Type*} (R : PMF α) (e1 e2 : α → Bool) :
    ((R.bind fun f1 => R.bind fun f2 => PMF.pure (e1 f1 != e2 f2)) true).toReal =
      ((R.map e1) true).toReal * (1 - ((R.map e2) true).toReal) +
        (1 - ((R.map e1) true).toReal) * ((R.map e2) true).toReal := by
  rw [bind_bind_map R e1 e2 (fun a b => a != b), ne_toReal]

theorem accept_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) (z : Bits N) :
    acceptProb (Rt R) G T z =
      ((∑ w : Bits n, (acceptProb R G T z * acceptProb R G T (G w) +
          (1 - acceptProb R G T z) * (1 - acceptProb R G T (G w)))) / 2 ^ n +
        (∑ u : Bits N, (acceptProb R G T z * (1 - acceptProb R G T u) +
          (1 - acceptProb R G T z) * acceptProb R G T u)) / 2 ^ N) / 2 := by
  unfold acceptProb
  simp only [Rt, PMF.map_bind, PMF.pure_map, eval_comb]
  simp only [bind_unif, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  simp only [inner_eq, inner_ne]
  have hn : ((Fintype.card (Bits n) : ℕ) : ℝ) = 2 ^ n := by simp [Bits]
  have hN : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hN, Fintype.card_bool]
  have e1 : ∀ x : ℝ, (2 : ℝ) ^ N * x / 2 ^ N = x := fun x => by field_simp
  have e2 : ∀ x : ℝ, (2 : ℝ) ^ n * x / 2 ^ n = x := fun x => by field_simp
  simp only [e1, e2, Nat.cast_ofNat]

theorem sum_affine {ι : Type*} [Fintype ι] (c d : ℝ) (x : ι → ℝ) :
    ∑ i, (c + d * x i) = (Fintype.card ι : ℝ) * c + d * ∑ i, x i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem sum_affine' {ι : Type*} [Fintype ι] (c d : ℝ) (x : ι → ℝ) :
    ∑ i, (c + x i * d) = (Fintype.card ι : ℝ) * c + d * ∑ i, x i := by
  rw [← sum_affine]; exact Finset.sum_congr rfl fun i _ => by ring

theorem card_bits_real (k : ℕ) : ((Fintype.card (Bits k) : ℕ) : ℝ) = 2 ^ k := by simp [Bits]

theorem acc_affine {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) (z : Bits N) :
    acceptProb (Rt R) G T z =
      (1 - (∑ w : Bits n, acceptProb R G T (G w)) / 2 ^ n +
          (∑ u : Bits N, acceptProb R G T u) / 2 ^ N) / 2 +
        acceptProb R G T z * ((∑ w : Bits n, acceptProb R G T (G w)) / 2 ^ n -
          (∑ u : Bits N, acceptProb R G T u) / 2 ^ N) := by
  rw [accept_Rt]
  have h1 : ∑ w : Bits n, (acceptProb R G T z * acceptProb R G T (G w) +
      (1 - acceptProb R G T z) * (1 - acceptProb R G T (G w))) =
      ∑ w : Bits n, ((1 - acceptProb R G T z) +
        (2 * acceptProb R G T z - 1) * acceptProb R G T (G w)) :=
    Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ u : Bits N, (acceptProb R G T z * (1 - acceptProb R G T u) +
      (1 - acceptProb R G T z) * acceptProb R G T u) =
      ∑ u : Bits N, (acceptProb R G T z +
        (1 - 2 * acceptProb R G T z) * acceptProb R G T u) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2, sum_affine, sum_affine, card_bits_real, card_bits_real]
  field_simp
  ring

theorem SAdv_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) : SAdv (Rt R) G T = SAdv R G T ^ 2 := by
  unfold SAdv
  simp only [acc_affine]
  rw [sum_affine', sum_affine', card_bits_real, card_bits_real]
  field_simp
  ring

end L3

open StretchDepth L3 in
theorem L3_sol {n N m M : ℕ} (hN : n < N) (hM : m < M) (γ ε : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (H : Bits m → RoundTree n N M)
    (R : PMF (Bits N → QProc n N M))
    (hR : ∀ (G : Bits n → Bits N) (T : Bits M → Bool), γ ≤ advH H G T → ε ≤ |SAdv R G T|) :
    ∃ Rt : PMF (Bits N → QProc n N M),
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), 0 ≤ SAdv Rt G T) ∧
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), γ ≤ advH H G T → ε ^ 2 ≤ SAdv Rt G T) ∧
      ∀ q : ℕ, WithinQueries R q → WithinQueries Rt (3 * q + 1) := by
  refine ⟨Rt R, fun G T => ?_, fun G T h => ?_, fun q hq => within_Rt R q hq⟩
  · rw [SAdv_Rt]; positivity
  · rw [SAdv_Rt, ← sq_abs (SAdv R G T)]
    exact pow_le_pow_left₀ hε0.le (hR G T h) 2


namespace T1
open StretchDepth CQ

theorem probGS_not {n N : ℕ} (p : ℝ) (E : (Bits n → Bits N) → Finset (Bits n) → Prop) :
    probGS p (fun G S => ¬ E G S) = 1 - probGS p E := by
  classical
  unfold probGS
  have key : avgGS p (fun G S => (fun _ _ => (1 : ℝ)) G S - (if E G S then (1 : ℝ) else 0)) =
      1 - avgGS p (fun G S => if E G S then (1 : ℝ) else 0) := by
    rw [CB.avgGS_sub, CB.avgGS_one]
  rw [← key]
  congr 1
  funext G S
  by_cases h : E G S <;> simp [h]

/-- two events of probability `> 1/2` meet -/
theorem meet {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E1 E2 : (Bits n → Bits N) → Finset (Bits n) → Prop)
    (h1 : 1 / 2 < probGS p E1) (h2 : 1 / 2 < probGS p E2) : ∃ G S, E1 G S ∧ E2 G S := by
  by_contra hcon
  push_neg at hcon
  have := CA.probGS_mono p hp0 hp1 E1 (fun G S => ¬ E2 G S) hcon
  rw [probGS_not] at this
  linarith

theorem qs_bound (q ε B : ℝ) (hq : 2 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hB : 1 ≤ B) :
    q * (B * (3 * q + 1) ^ 2 / ε ^ 2) ≤ 16 * B * (q / ε) ^ 3 := by
  have h1 : q * (B * (3 * q + 1) ^ 2) ≤ 16 * B * q ^ 3 := by
    have h : (3 * q + 1) ^ 2 ≤ 16 * q ^ 2 := by nlinarith
    have hBq : 0 ≤ q * B := by positivity
    calc q * (B * (3 * q + 1) ^ 2) = (q * B) * (3 * q + 1) ^ 2 := by ring
      _ ≤ (q * B) * (16 * q ^ 2) := mul_le_mul_of_nonneg_left h hBq
      _ = 16 * B * q ^ 3 := by ring
  have he : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  have h2 : 1 / ε ^ 2 ≤ 1 / ε ^ 3 := one_div_le_one_div_of_le (by positivity) he
  have h3 : (0 : ℝ) ≤ 16 * B * q ^ 3 := by positivity
  have h4 : (0 : ℝ) ≤ 1 / ε ^ 2 := by positivity
  calc q * (B * (3 * q + 1) ^ 2 / ε ^ 2) = (q * (B * (3 * q + 1) ^ 2)) * (1 / ε ^ 2) := by ring
    _ ≤ (16 * B * q ^ 3) * (1 / ε ^ 3) := mul_le_mul h1 h2 h4 h3
    _ = 16 * B * (q / ε) ^ 3 := by rw [div_pow]; ring

end T1

open StretchDepth CQ T1 in
theorem T1_sol :
    ∃ c C₁ C₂ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n N m M q d : ℕ) (ε : ℝ) (H : Bits m → RoundTree n N M)
        (R : PMF (Bits N → QProc n N M)),
        n < N → m < M → 2 ≤ q → 1 ≤ d → 0 < ε → ε ≤ 1 →
        (q : ℝ) ≤ (2 : ℝ) ^ (c * n) → ε⁻¹ ≤ (2 : ℝ) ^ (c * n) →
        IsPRGReduction H R q (9 / 10) ε d →
        0 < (n : ℝ) - C₂ * Real.logb 2 ((q : ℝ) / ε) ∧
          (M : ℝ) ≤ ((m : ℝ) + C₁ * Real.logb 2 ((q : ℝ) * d)) *
            ((N : ℝ) / ((n : ℝ) - C₂ * Real.logb 2 ((q : ℝ) / ε))) ^ d := by
  classical
  obtain ⟨Ca, hCa, hA⟩ := CA_sol
  obtain ⟨Cb, hCb, hBc⟩ := CB_sol
  set B : ℝ := max Cb 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  set K : ℝ := Real.logb 2 (16 * B) with hKdef
  have hK0 : 0 ≤ K := Real.logb_nonneg (by norm_num) (by linarith)
  have hC2 : 0 < K + 3 := by linarith
  refine ⟨1 / (4 * (K + 3)), 2 * Ca, K + 3, by positivity, by positivity, hC2, ?_⟩
  intro n N m M q d ε H R hN hM hq hd hε0 hε1 hqc hεc hRed
  obtain ⟨hH, hRq, hRadv⟩ := hRed
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- n is positive
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero] at hqc
      linarith
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := 1 / (4 * (K + 3)) with hc
  have hc0 : 0 < c := by positivity
  set Lq : ℝ := Real.logb 2 ((q : ℝ) / ε) with hLq
  have hqe : (2 : ℝ) ≤ (q : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hLq1 : 1 ≤ Lq := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hqe
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hLq2 : Lq ≤ 2 * c * n := by
    have h1 : (q : ℝ) / ε ≤ (2 : ℝ) ^ (2 * c * n) := by
      rw [div_eq_mul_inv, show 2 * c * (n : ℝ) = c * n + c * n by ring,
        Real.rpow_add (by norm_num)]
      exact mul_le_mul hqc hεc (by positivity) (by positivity)
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hhalf : (K + 3) * Lq ≤ n / 2 := by
    have h1 : (K + 3) * Lq ≤ (K + 3) * (2 * c * n) := mul_le_mul_of_nonneg_left hLq2 hC2.le
    have h2 : (K + 3) * (2 * c * n) = n / 2 := by
      rw [hc]; field_simp; ring
    linarith
  have hden : 0 < (n : ℝ) - (K + 3) * Lq := by linarith
  refine ⟨hden, ?_⟩
  by_contra hcon
  push_neg at hcon
  -- the parameter s
  set s : ℝ := B * (3 * (q : ℝ) + 1) ^ 2 / ε ^ 2 with hs
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h2 : (1 : ℝ) ≤ (3 * (q : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hqs_pos : (0 : ℝ) < q * s := by positivity
  have hlog : Real.logb 2 ((q : ℝ) * s) ≤ (K + 3) * Lq := by
    have h1 := T1.qs_bound q ε B hq2 hε0 hε1 hB1
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hqs_pos h1
    have hqe0 : (0 : ℝ) < (q : ℝ) / ε := by linarith
    have h3 : Real.logb 2 (16 * B * ((q : ℝ) / ε) ^ 3) = K + 3 * Lq := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      push_cast
      ring
    rw [h3] at h2
    nlinarith
  have hqs : (q : ℝ) * s < 2 ^ n := by
    by_contra h
    push_neg at h
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith
  have hp1 : s / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hp0 : 0 ≤ s / 2 ^ n := by positivity
  have hell : (n : ℝ) - (K + 3) * Lq ≤ ell n q s := by
    unfold ell; linarith
  -- claim (a)
  set L : ℝ := Real.logb 2 ((q : ℝ) * d) with hL
  have hL1 : 1 ≤ L := by
    have h1 : (2 : ℝ) ≤ (q : ℝ) * d := by nlinarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hell0 : 0 < ell n q s := lt_of_lt_of_le hden hell
  have hpow : ((N : ℝ) / ell n q s) ^ d ≤ ((N : ℝ) / ((n : ℝ) - (K + 3) * Lq)) ^ d :=
    pow_le_pow_left₀ (div_nonneg hN0 hell0.le) (div_le_div_of_nonneg_left hN0 hden hell) d
  have hA' : ((m : ℝ) + Ca * (1 + L)) * ((N : ℝ) / ell n q s) ^ d ≤ M := by
    have h1 : (m : ℝ) + Ca * (1 + L) ≤ (m : ℝ) + 2 * Ca * L := by
      have := mul_le_mul_of_nonneg_left hL1 hCa.le
      linarith
    have h0 : (0 : ℝ) ≤ (m : ℝ) + Ca * (1 + L) := by
      have h01 : 0 ≤ Ca * (1 + L) := mul_nonneg hCa.le (by linarith)
      have h02 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h2 : (0 : ℝ) ≤ ((N : ℝ) / ((n : ℝ) - (K + 3) * Lq)) ^ d :=
      pow_nonneg (div_nonneg hN0 hden.le) d
    have := mul_le_mul h1 hpow (pow_nonneg (div_nonneg hN0 hell0.le) d) (by linarith)
    exact this.trans hcon.le
  have hEa := hA n N m M q d s H hN hM (by omega) hd hs1 hqs hH hA'
  -- Lemma 3 and claim (b)
  obtain ⟨Rt, hRt0, hRtadv, hRtq⟩ := L3_sol hN hM (9 / 10) ε (by norm_num) (by norm_num)
    hε0 hε1 H R hRadv
  have hmax : max (3 * q + 1) q = 3 * q + 1 := max_eq_left (by omega)
  have hsb : Cb * ((max (3 * q + 1) q : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ s := by
    rw [hmax, hs]
    push_cast
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hEb := hBc n N m M (3 * q + 1) q (ε ^ 2) s H Rt hN hM (by omega) (by omega)
    (by positivity) (pow_le_one₀ hε0.le hε1) hsb hp1 (hRtq q hRq) (fun G x => (hH G x).1) hRt0
  obtain ⟨G, S, h1, h2⟩ := T1.meet (s / 2 ^ n) hp0 hp1 _ _ hEa hEb
  have := hRtadv G (testOf H (freeOn G S)) h1
  linarith





namespace PAR
open StretchDepth

variable {n N A B C : ℕ}

def mapT (f : Bits A → Bits B) : RoundTree n N A → RoundTree n N B
  | .output y => .output (f y)
  | .round ws k => .round ws (fun a => mapT f (k a))

def lIdx {α : Type} (ws1 ws2 : List α) (i : Fin ws1.length) : Fin (ws1 ++ ws2).length :=
  ⟨i.val, by rw [List.length_append]; omega⟩

def rIdx {α : Type} (ws1 ws2 : List α) (i : Fin ws2.length) : Fin (ws1 ++ ws2).length :=
  ⟨ws1.length + i.val, by rw [List.length_append]; omega⟩

def par (f : Bits A → Bits B → Bits C) : RoundTree n N A → RoundTree n N B → RoundTree n N C
  | .output y1, t2 => mapT (f y1) t2
  | .round ws1 k1, .output y2 => .round ws1 (fun a => par f (k1 a) (.output y2))
  | .round ws1 k1, .round ws2 k2 =>
      .round (ws1 ++ ws2) (fun a =>
        par f (k1 (fun i => a (lIdx ws1 ws2 i))) (k2 (fun i => a (rIdx ws1 ws2 i))))

theorem run_mapT (G : Bits n → Bits N) (f : Bits A → Bits B) (t : RoundTree n N A) :
    run G (mapT f t) = f (run G t) := by
  induction t with
  | output y => rfl
  | round ws k ih => simp only [mapT, run]; exact ih _

theorem queries_mapT (G : Bits n → Bits N) (f : Bits A → Bits B) (t : RoundTree n N A) :
    queriesOf G (mapT f t) = queriesOf G t := by
  induction t with
  | output y => rfl
  | round ws k ih => simp only [mapT, queriesOf]; rw [ih]

theorem ans_l (G : Bits n → Bits N) (ws1 ws2 : List (Bits n)) :
    (fun i => (fun j : Fin (ws1 ++ ws2).length => G ((ws1 ++ ws2).get j)) (lIdx ws1 ws2 i)) =
      fun i => G (ws1.get i) := by
  funext i
  simp [lIdx, List.getElem_append_left]

theorem ans_r (G : Bits n → Bits N) (ws1 ws2 : List (Bits n)) :
    (fun i => (fun j : Fin (ws1 ++ ws2).length => G ((ws1 ++ ws2).get j)) (rIdx ws1 ws2 i)) =
      fun i => G (ws2.get i) := by
  funext i
  simp [rIdx, List.getElem_append_right]

theorem run_par (G : Bits n → Bits N) (f : Bits A → Bits B → Bits C) (t1 : RoundTree n N A)
    (t2 : RoundTree n N B) : run G (par f t1 t2) = f (run G t1) (run G t2) := by
  induction t1 generalizing t2 with
  | output y => simp only [par, run]; exact run_mapT G _ t2
  | round ws1 k1 ih =>
    cases t2 with
    | output y2 => simp only [par, run]; rw [ih]; rfl
    | round ws2 k2 =>
      simp only [par, run]
      rw [ih, ans_l, ans_r]

theorem counts_par (G : Bits n → Bits N) (f : Bits A → Bits B → Bits C) (t1 : RoundTree n N A)
    (t2 : RoundTree n N B) :
    numQueries G (par f t1 t2) = numQueries G t1 + numQueries G t2 ∧
      numRounds G (par f t1 t2) = max (numRounds G t1) (numRounds G t2) := by
  induction t1 generalizing t2 with
  | output y =>
    simp only [par, numQueries, numRounds, queries_mapT, queriesOf]
    simp
  | round ws1 k1 ih =>
    cases t2 with
    | output y2 =>
      obtain ⟨h1, h2⟩ := ih (fun i => G (ws1.get i)) (.output y2)
      simp only [numQueries, numRounds] at h1 h2
      simp only [par, numQueries, numRounds, queriesOf, List.flatten_cons, List.length_append,
        List.length_cons, h1, h2]
      simp
    | round ws2 k2 =>
      obtain ⟨h1, h2⟩ := ih (fun i => G (ws1.get i)) (k2 (fun i => G (ws2.get i)))
      simp only [numQueries, numRounds] at h1 h2
      simp only [par, numQueries, numRounds, queriesOf, List.flatten_cons, List.length_append,
        List.length_cons]
      rw [ans_l, ans_r, h1, h2]
      constructor
      · omega
      · omega

/-- the `j`-tuple of one-bit trees, run in parallel -/
def tup : (j : ℕ) → (Fin j → RoundTree n N 1) → RoundTree n N j
  | 0, _ => .output Fin.elim0
  | j + 1, ts => par (fun (y : Bits j) (b : Bits 1) => (Fin.snoc y (b 0) : Bits (j + 1)))
      (tup j (fun i => ts i.castSucc)) (ts (Fin.last j))

theorem run_tup (G : Bits n → Bits N) (j : ℕ) (ts : Fin j → RoundTree n N 1) :
    run G (tup j ts) = fun i => run G (ts i) 0 := by
  induction j with
  | zero => funext i; exact i.elim0
  | succ j ih =>
    simp only [tup]
    rw [run_par, ih]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp

theorem counts_tup (G : Bits n → Bits N) (q d : ℕ) (j : ℕ) (ts : Fin j → RoundTree n N 1)
    (h : ∀ i, numQueries G (ts i) ≤ q ∧ numRounds G (ts i) ≤ d) :
    numQueries G (tup j ts) ≤ j * q ∧ numRounds G (tup j ts) ≤ d := by
  induction j with
  | zero => simp [tup, numQueries, numRounds, queriesOf]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => ts i.castSucc) (fun i => h _)
    obtain ⟨h3, h4⟩ := h (Fin.last j)
    obtain ⟨h5, h6⟩ := counts_par G (fun (y : Bits j) (b : Bits 1) =>
      (Fin.snoc y (b 0) : Bits (j + 1))) (tup j (fun i => ts i.castSucc)) (ts (Fin.last j))
    simp only [tup]
    rw [h5, h6]
    constructor
    · rw [Nat.succ_mul]; omega
    · exact max_le h2 h4

end PAR


namespace T2
open StretchDepth StretchDepth.Supplement

/-- the PRG construction obtained by evaluating the PRF on the fixed inputs `u` -/
def Hof {n N k ℓ t : ℕ} (F : Bits k → Bits ℓ → RoundTree n N 1) (u : Fin t ↪ Bits ℓ) :
    Bits k → RoundTree n N t :=
  fun x => PAR.tup t (fun i => F x (u i))

theorem adv_eq {n N k ℓ t : ℕ} (F : Bits k → Bits ℓ → RoundTree n N 1) (u : Fin t ↪ Bits ℓ)
    (G : Bits n → Bits N) (T : Bits t → Bool) : advH (Hof F u) G T = advPRF F G u T := by
  unfold advH advPRF Hof prfEval
  simp only [PAR.run_tup]

theorem cons {n N k ℓ t : ℕ} (F : Bits k → Bits ℓ → RoundTree n N 1) (u : Fin t ↪ Bits ℓ)
    (q d : ℕ) (h : ∀ u : Bits ℓ, IsConstruction (fun x => F x u) q d) :
    IsConstruction (Hof F u) (t * q) d := by
  intro G x
  exact PAR.counts_tup G q d t _ (fun i => h (u i) G x)

theorem within_mono {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (q q' : ℕ) (hq : q ≤ q')
    (h : WithinQueries R q) : WithinQueries R q' :=
  fun f hf z G T => (h f hf z G T).trans hq

end T2

open StretchDepth StretchDepth.Supplement T2 in
theorem solution :
    ∀ a : ℝ, 0 < a → ∃ δ C₁ C₂ : ℝ, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n N k ℓ t q d : ℕ) (ε : ℝ) (F : Bits k → Bits ℓ → RoundTree n N 1)
        (R : (Fin t ↪ Bits ℓ) → PMF (Bits N → QProc n N t)),
        n < N → 1 ≤ k → 1 ≤ ℓ → 1 ≤ q → 1 ≤ d → 1 ≤ t → t ≤ 2 ^ ℓ → 0 < ε → ε ≤ 1 →
        (q : ℝ) ≤ ((n : ℝ) * t) ^ a → ε⁻¹ ≤ ((n : ℝ) * t) ^ a →
        Real.logb 2 ((n : ℝ) * t * q) ≤ δ * n →
        IsPRFConstruction F R q (9 / 10) ε d →
        0 < (n : ℝ) - C₂ * Real.logb 2 ((n : ℝ) * t * q) ∧
          (t : ℝ) ≤ ((k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d)) *
            ((N : ℝ) / ((n : ℝ) - C₂ * Real.logb 2 ((n : ℝ) * t * q))) ^ d := by
  classical
  intro a ha
  obtain ⟨c, C₁, C₂, hc, hC1, hC2, hT⟩ := T1_sol
  have ha1 : 0 < 1 + a := by linarith
  refine ⟨min (c / (1 + a)) (1 / (2 * (C₂ * (1 + a)))), C₁, C₂ * (1 + a),
    lt_min (by positivity) (by positivity), hC1, by positivity, ?_⟩
  intro n N k ℓ t q d ε F R hN hk hℓ hq hd ht htl hε0 hε1 hqa hεa hΛδ hPRF
  set δ : ℝ := min (c / (1 + a)) (1 / (2 * (C₂ * (1 + a)))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ c / (1 + a) := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * (C₂ * (1 + a))) := min_le_right _ _
  clear_value δ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- n ≥ 1
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero, zero_mul] at hqa
      rw [Real.zero_rpow ha.ne'] at hqa
      linarith
    · exact h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Λ : ℝ := Real.logb 2 ((n : ℝ) * t * q) with hΛ
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) * t := by nlinarith
  have hntq1 : (1 : ℝ) ≤ (n : ℝ) * t * q := by nlinarith
  have hΛ0 : 0 ≤ Λ := Real.logb_nonneg (by norm_num) hntq1
  have hpowΛ : (2 : ℝ) ^ Λ = (n : ℝ) * t * q :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  clear_value Λ
  -- the denominator
  have hC2a : 0 < C₂ * (1 + a) := by positivity
  have hdenhalf : C₂ * (1 + a) * Λ ≤ n / 2 := by
    have h1 : C₂ * (1 + a) * Λ ≤ C₂ * (1 + a) * (δ * n) :=
      mul_le_mul_of_nonneg_left hΛδ hC2a.le
    have h2 : C₂ * (1 + a) * (δ * n) ≤ C₂ * (1 + a) * (1 / (2 * (C₂ * (1 + a))) * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ2 hn0.le) hC2a.le
    have h3 : C₂ * (1 + a) * (1 / (2 * (C₂ * (1 + a))) * n) = n / 2 := by
      field_simp
    linarith
  have hden : 0 < (n : ℝ) - C₂ * (1 + a) * Λ := by linarith
  refine ⟨hden, ?_⟩
  have hNr : (n : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hLd : 0 ≤ Real.logb 2 ((n : ℝ) * t * q * d) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  by_cases hkt : t ≤ k
  · -- trivial case
    have hX : (1 : ℝ) ≤ (N : ℝ) / ((n : ℝ) - C₂ * (1 + a) * Λ) := by
      rw [le_div_iff₀ hden]
      have : 0 ≤ C₂ * (1 + a) * Λ := mul_nonneg hC2a.le hΛ0
      linarith
    have hXd : (1 : ℝ) ≤ ((N : ℝ) / ((n : ℝ) - C₂ * (1 + a) * Λ)) ^ d := one_le_pow₀ hX
    have hkt' : (t : ℝ) ≤ k := by exact_mod_cast hkt
    have hA : (k : ℝ) ≤ (k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d) := by
      have := mul_nonneg hC1.le hLd
      linarith
    calc (t : ℝ) ≤ k := hkt'
      _ ≤ (k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d) := hA
      _ = ((k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hXd (by linarith)
  · push_neg at hkt
    obtain ⟨hF, hRq, hRadv⟩ := hPRF
    obtain ⟨u⟩ : Nonempty (Fin t ↪ Bits ℓ) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Bits] using htl)
    have ht2 : 2 ≤ t := by omega
    have htq2 : 2 ≤ t * q := by
      have := Nat.mul_le_mul ht2 hq
      omega
    have hcast : ((t * q : ℕ) : ℝ) = (t : ℝ) * q := by push_cast; ring
    have htq_le : (t : ℝ) * q ≤ (n : ℝ) * t * q := by nlinarith
    have hδn : δ * n ≤ c * n := by
      have h1 : c / (1 + a) ≤ c := div_le_self hc.le (by linarith)
      exact mul_le_mul_of_nonneg_right (hδ1.trans h1) hn0.le
    have haδn : a * (δ * n) ≤ c * n := by
      have h0 : a / (1 + a) ≤ 1 := by rw [div_le_one ha1]; linarith
      have h1 : a * (c / (1 + a)) ≤ c := by
        have e : a * (c / (1 + a)) = c * (a / (1 + a)) := by ring
        rw [e]
        exact mul_le_of_le_one_right hc.le h0
      have h2 : a * δ ≤ a * (c / (1 + a)) := mul_le_mul_of_nonneg_left hδ1 ha.le
      have := mul_le_mul_of_nonneg_right (h2.trans h1) hn0.le
      rw [← mul_assoc]
      exact this
    have hqc : ((t * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * n) := by
      rw [hcast]
      refine htq_le.trans ?_
      rw [← hpowΛ]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hΛδ.trans hδn)
    have hεc : ε⁻¹ ≤ (2 : ℝ) ^ (c * n) := by
      refine hεa.trans ?_
      have h1 : ((n : ℝ) * t) ^ a ≤ ((n : ℝ) * t * q) ^ a :=
        Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_right (by linarith) hq1) ha.le
      refine h1.trans ?_
      rw [← hpowΛ, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : Λ * a ≤ a * (δ * n) := by
        have := mul_le_mul_of_nonneg_left hΛδ ha.le
        linarith
      linarith
    have hRed : IsPRGReduction (Hof F u) (R u) (t * q) (9 / 10) ε d := by
      refine ⟨cons F u q d hF, within_mono (R u) q (t * q) (Nat.le_mul_of_pos_left q (by omega)) (hRq u), ?_⟩
      intro G T hadv
      rw [adv_eq] at hadv
      exact hRadv u G T hadv
    obtain ⟨hden1, hmain⟩ := hT n N k t (t * q) d ε (Hof F u) (R u) hN hkt htq2 hd hε0 hε1
      hqc hεc hRed
    simp only [Nat.cast_mul] at hden1 hmain
    -- compare logs
    have htq0 : (0 : ℝ) < (t : ℝ) * q := by positivity
    have hεi0 : 0 < ε⁻¹ := inv_pos.2 hε0
    have hlog1 : Real.logb 2 ((t : ℝ) * q / ε) ≤ (1 + a) * Λ := by
      rw [div_eq_mul_inv, Real.logb_mul htq0.ne' hεi0.ne']
      have h1 : Real.logb 2 ((t : ℝ) * q) ≤ Λ := by
        rw [hΛ]
        exact Real.logb_le_logb_of_le (b := 2) (by norm_num) htq0 htq_le
      have h2 : Real.logb 2 ε⁻¹ ≤ a * Λ := by
        have h3 : ε⁻¹ ≤ ((n : ℝ) * t * q) ^ a :=
          hεa.trans (Real.rpow_le_rpow (by linarith)
            (le_mul_of_one_le_right (by linarith) hq1) ha.le)
        have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hεi0 h3
        rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith), ← hΛ] at h4
        exact h4
      linarith
    have hlog2 : Real.logb 2 ((t : ℝ) * q * d) ≤ Real.logb 2 ((n : ℝ) * t * q * d) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right htq_le (by linarith))
    have hdle : (n : ℝ) - C₂ * (1 + a) * Λ ≤ (n : ℝ) - C₂ * Real.logb 2 ((t : ℝ) * q / ε) := by
      have := mul_le_mul_of_nonneg_left hlog1 hC2.le
      linarith
    have hpow : ((N : ℝ) / ((n : ℝ) - C₂ * Real.logb 2 ((t : ℝ) * q / ε))) ^ d ≤
        ((N : ℝ) / ((n : ℝ) - C₂ * (1 + a) * Λ)) ^ d :=
      pow_le_pow_left₀ (div_nonneg hN0 hden1.le) (div_le_div_of_nonneg_left hN0 hden hdle) d
    have hfac : (k : ℝ) + C₁ * Real.logb 2 ((t : ℝ) * q * d) ≤
        (k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d) := by
      have := mul_le_mul_of_nonneg_left hlog2 hC1.le
      linarith
    have hfac0 : (0 : ℝ) ≤ (k : ℝ) + C₁ * Real.logb 2 ((n : ℝ) * t * q * d) := by
      have := mul_nonneg hC1.le hLd
      linarith
    exact hmain.trans (mul_le_mul hfac hpow
      (pow_nonneg (div_nonneg hN0 hden1.le) d) hfac0)
