-- Prove2me | solution 1 for StretchDepth.key_claim_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:58:39.368831+00:00
-- url     : https://prove2.me/submissions/9dd9407f-db4f-4514-892d-c63f13f63716

import Mathlib
import Definitions.hex_3b.hex_e8.Def_StretchDepth_IsConstruction
import Definitions.hex_74.hex_4a.Def_StretchDepth_crit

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
theorem solution {n N m M : ℕ} (hN : n < N) (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (s : ℝ)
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
