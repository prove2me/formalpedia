-- Prove2me | solution 1 for IDPDilation.proposition_24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:54.148805+00:00
-- url     : https://prove2.me/submissions/f1aad5ba-23c4-490d-abc0-9394f639415e

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Theorems.hex_ab.hex_8f.Thm_IDPDilation_period_lower_bound

namespace IDPDilation.P24Aux

open FourBlockIP.FPT

def G (Δ N : ℕ) {m : ℕ} (k j : Fin m) : ℤ :=
  if k.val = 0 then ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ)
  else if j.val + 1 = k.val then (Δ : ℤ) else if j = k then -1 else 0

theorem sum_digits (Δ N : ℕ) : ∀ m : ℕ,
    ∑ j : Fin m, (N / Δ ^ (j : ℕ) % Δ) * Δ ^ (j : ℕ) = N % Δ ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_digits Δ N m, Nat.mod_pow_succ (b := Δ) (x := N) (k := m)]
    ring

theorem row_eq {m : ℕ} (Δ N : ℕ) (v : Fin m → ℤ) (i : Fin m) (hi : i.val ≠ 0) :
    ∑ j : Fin m, G Δ N i j * v j = Δ * v ⟨i.val - 1, by omega⟩ - v i := by
  let ip : Fin m := ⟨i.val - 1, by omega⟩
  have hip : ip.val + 1 = i.val := by simp [ip]; omega
  have hne : ip ≠ i := by intro h; rw [Fin.ext_iff] at h; simp [ip] at h; omega
  unfold G
  simp only [hi, if_false]
  rw [Fintype.sum_eq_add ip i hne]
  · simp only [hip, if_true, hne, if_false, show ¬ (i.val + 1 = i.val) by omega]
    ring
  · intro j hj
    have hj1 : j ≠ i := hj.2
    have hj2 : j.val + 1 ≠ i.val := by
      intro h; apply hj.1; ext; simp [ip]; omega
    simp [hj1, hj2]

theorem row0_eq {m : ℕ} (Δ N : ℕ) (v : Fin m → ℤ) (i : Fin m) (hi : i.val = 0) :
    ∑ j : Fin m, G Δ N i j * v j = ∑ j : Fin m, ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ) * v j := by
  simp only [G, hi, if_true]

theorem gadget_iff (Δ N p : ℕ) (hN : N < Δ ^ (p + 1)) (v : Fin (p + 1) → ℤ) (out : ℤ) :
    (∀ k : Fin (p + 1), ∑ j, G Δ N k j * v j - (if k = 0 then out else 0) = 0) ↔
    ((∀ j : Fin (p + 1), v j = (Δ : ℤ) ^ (j : ℕ) * v 0) ∧ out = N * v 0) := by
  have hdig : ∑ j : Fin (p + 1), ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ) * (Δ : ℤ) ^ (j : ℕ) = N := by
    have := sum_digits Δ N (p + 1)
    rw [Nat.mod_eq_of_lt hN] at this
    exact_mod_cast this
  have hsum : ∀ w : Fin (p + 1) → ℤ, (∀ j : Fin (p + 1), w j = (Δ : ℤ) ^ (j : ℕ) * w 0) →
      ∑ j : Fin (p + 1), ((N / Δ ^ (j : ℕ) % Δ : ℕ) : ℤ) * w j = N * w 0 := by
    intro w hw
    rw [← hdig, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j]; ring
  constructor
  · intro h
    have hp : ∀ j : ℕ, (hj : j < p + 1) → v ⟨j, hj⟩ = (Δ : ℤ) ^ j * v 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have := h ⟨j + 1, hj⟩
        rw [row_eq Δ N _ _ (by simp)] at this
        have hne : (⟨j + 1, hj⟩ : Fin (p + 1)) ≠ 0 := by
          intro e; rw [Fin.ext_iff] at e; simp at e
        simp only [hne, if_false, sub_zero, Nat.add_sub_cancel] at this
        rw [pow_succ, mul_comm _ (Δ : ℤ), mul_assoc, ← ih (by omega)]
        linarith
    have hv : ∀ j : Fin (p + 1), v j = (Δ : ℤ) ^ (j : ℕ) * v 0 := fun j => hp j.val j.isLt
    refine ⟨hv, ?_⟩
    have := h 0
    rw [row0_eq Δ N _ _ rfl, hsum v hv] at this
    simp only [if_true] at this
    linarith
  · rintro ⟨hv, hout⟩ k
    by_cases hk : k.val = 0
    · have hk' : k = 0 := Fin.ext hk
      rw [row0_eq Δ N _ _ hk, hsum v hv]
      simp [hk', hout]
    · have hk' : k ≠ 0 := fun e => hk (by rw [e]; rfl)
      rw [row_eq Δ N _ _ hk]
      simp only [hk', if_false, sub_zero]
      rw [hv k, hv ⟨k.val - 1, by omega⟩]
      have : (Δ : ℤ) ^ (k : ℕ) = Δ * Δ ^ (k.val - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring

abbrev Row (Γ p : ℕ) := Fin 2 ⊕ (Fin Γ × Fin 2 × Fin (p + 1))
abbrev Col (Γ p : ℕ) := Fin Γ × Option (Fin 2 × Fin (p + 1))

def Bf (Δ p Γ : ℕ) : Row Γ p → Col Γ p → ℤ
  | Sum.inl a, (_, o) =>
      if a = 0 then (if o = some (1, 0) then 1 else 0) else (if o = none then 1 else 0)
  | Sum.inr (b, g, k), (b', some (g', j)) =>
      if b = b' then (if g' = g then G Δ (b.val + 1) k j else 0) -
        (if k = 0 ∧ g = 0 ∧ g' = 1 ∧ j = 0 then 1 else 0) else 0
  | Sum.inr (b, g, k), (b', none) => if b = b' ∧ k = 0 ∧ g = 1 then -1 else 0

def outC {Γ p : ℕ} (b : Fin Γ) (g : Fin 2) : Col Γ p :=
  if g = 0 then (b, some (1, 0)) else (b, none)

theorem sum_inr (Δ p Γ : ℕ) (X : Col Γ p → ℤ) (b : Fin Γ) (g : Fin 2) (k : Fin (p + 1)) :
    ∑ c, Bf Δ p Γ (Sum.inr (b, g, k)) c * X c =
      ∑ j, G Δ (b.val + 1) k j * X (b, some (g, j)) - (if k = 0 then X (outC b g) else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases g <;> by_cases hk : k = 0 <;>
      simp [Bf, outC, hk] <;> ring
  · intro b' _ hb
    apply Finset.sum_eq_zero
    intro o _
    rcases o with _ | ⟨g', j⟩
    · simp [Bf, Ne.symm hb]
    · simp [Bf, Ne.symm hb]
  · simp

theorem sum_inl0 (Δ p Γ : ℕ) (X : Col Γ p → ℤ) :
    ∑ c, Bf Δ p Γ (Sum.inl 0) c * X c = ∑ b, X (b, some (1, 0)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Bf]

theorem sum_inl1 (Δ p Γ : ℕ) (X : Col Γ p → ℤ) :
    ∑ c, Bf Δ p Γ (Sum.inl 1) c * X c = ∑ b, X (b, none) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_option]
  simp [Bf]

theorem G_abs (Δ N : ℕ) (hΔ : 1 ≤ Δ) {m : ℕ} (k j : Fin m) : |G Δ N k j| ≤ Δ := by
  unfold G
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt _ (by omega)).le
  · simp
  · simp; exact_mod_cast hΔ
  · simp

theorem Bf_abs (Δ p Γ : ℕ) (hΔ : 1 ≤ Δ) (r : Row Γ p) (c : Col Γ p) :
    |Bf Δ p Γ r c| ≤ Δ := by
  have h1 : (1 : ℤ) ≤ Δ := by exact_mod_cast hΔ
  rcases r with a | ⟨b, g, k⟩ <;> rcases c with ⟨b', _ | ⟨g', j⟩⟩
  · simp only [Bf]; split_ifs <;> simp [h1]
  · simp only [Bf]; split_ifs <;> simp [h1]
  · simp only [Bf]; split_ifs <;> simp [h1]
  · simp only [Bf]
    split_ifs with h2 h3 h4 h4
    · exfalso; obtain ⟨_, h5, h6, _⟩ := h4; rw [h3, h5] at h6; exact absurd h6 (by decide)
    · simpa using G_abs Δ (b.val + 1) hΔ k j
    · simp [h1]
    · simp
    · simp


/-! ### Dual treedepth -/

theorem union_of {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) (d : ℕ) (S T : Finset ρ)
    (hd : Disjoint S T) (hsep : ∀ i ∈ S, ∀ i' ∈ T, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hS : DualTDLe A d S) (hT : DualTDLe A d T) : DualTDLe A d (S ∪ T) := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simpa using hT
  rcases T.eq_empty_or_nonempty with h' | h'
  · subst h'; simpa using hS
  exact DualTDLe.split d S T hd h h' hsep hS hT

theorem td_mono {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) : ∀ d', d ≤ d' → DualTDLe A d' S := by
  induction h with
  | empty d => intro d' _; exact DualTDLe.empty d'
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    intro d' hd'; exact DualTDLe.split d' S T hd hS hT hsep (ih1 d' hd') (ih2 d' hd')
  | remove d S i hi _ ih =>
    intro d' hd'
    obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    exact DualTDLe.remove e S i hi (ih e (by omega))

theorem td_transfer {ρ ρ' τ τ' : Type} [DecidableEq ρ] [DecidableEq ρ'] (A : Matrix ρ τ ℤ)
    (A' : Matrix ρ' τ' ℤ) (e : ρ ↪ ρ') (h : τ' → τ) (hA : ∀ i j, A' (e i) j = A i (h j))
    {d : ℕ} {S : Finset ρ} (hS : DualTDLe A d S) : DualTDLe A' d (S.map e) := by
  induction hS with
  | empty d => simpa using DualTDLe.empty (A := A') d
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    rw [Finset.map_union]
    refine DualTDLe.split d _ _ ((Finset.disjoint_map e).2 hd) (hS.map) (hT.map) ?_ ih1 ih2
    intro i hi i' hi' j
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hi'
    rw [hA, hA]; exact hsep a ha a' ha' (h j)
  | remove d S i hi _ ih =>
    rw [Finset.map_insert]
    exact DualTDLe.remove d _ _ (by simpa using hi) ih

theorem biUnion_of {ρ τ ι : Type} [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ τ ℤ) (d : ℕ)
    (F : ι → Finset ρ)
    (hdisj : ∀ a b, a ≠ b → Disjoint (F a) (F b))
    (hsep : ∀ a b, a ≠ b → ∀ i ∈ F a, ∀ i' ∈ F b, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hF : ∀ a, DualTDLe A d (F a)) (s : Finset ι) : DualTDLe A d (s.biUnion F) := by
  induction s using Finset.induction_on with
  | empty => simpa using DualTDLe.empty (A := A) d
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert]
    refine union_of A d _ _ ?_ ?_ (hF a) ih
    · rw [Finset.disjoint_biUnion_right]; intro b hb
      exact hdisj a b (by rintro rfl; exact ha hb)
    · intro i hi i' hi' j
      obtain ⟨b, hb, hi''⟩ := Finset.mem_biUnion.1 hi'
      exact hsep a b (by rintro rfl; exact ha hb) i hi i' hi'' j

def ival (k a len : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < a + len

theorem path_main {k : ℕ} {τ : Type} (A : Matrix (Fin k) τ ℤ)
    (hpath : ∀ i i' : Fin k, i.val + 2 ≤ i'.val → ∀ j, A i j = 0 ∨ A i' j = 0) :
    ∀ d len a, a + len ≤ k → len < 2 ^ d → DualTDLe A d (ival k a len) := by
  intro d
  induction d with
  | zero =>
    intro len a _ hlen
    have : len = 0 := by simpa using hlen
    subst this
    have : ival k a 0 = ∅ := by
      ext i; simp [ival]
    rw [this]; exact DualTDLe.empty 0
  | succ d ih =>
    intro len a hak hlen
    rcases Nat.eq_zero_or_pos len with h0 | hpos
    · subst h0
      have : ival k a 0 = ∅ := by
        ext i; simp [ival]
      rw [this]; exact DualTDLe.empty _
    set h := len / 2 with hh
    have hmid : a + h < k := by omega
    let mid : Fin k := ⟨a + h, hmid⟩
    have hL := ih h a (by omega) (by rw [pow_succ] at hlen; omega)
    have hR := ih (len - h - 1) (a + h + 1) (by omega) (by rw [pow_succ] at hlen; omega)
    have hU := union_of A d _ _ (by
        rw [Finset.disjoint_left]; intro i hi hi'; simp [ival] at hi hi'; omega)
      (by
        intro i hi i' hi' j
        simp [ival] at hi hi'
        exact hpath i i' (by omega) j) hL hR
    have e : ival k a len = insert mid (ival k a h ∪ ival k (a + h + 1) (len - h - 1)) := by
      ext i
      simp only [ival, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, mid, Fin.ext_iff]
      omega
    rw [e]
    refine DualTDLe.remove d _ mid ?_ hU
    simp [ival, mid]

theorem path_td {k : ℕ} {τ : Type} (A : Matrix (Fin k) τ ℤ)
    (hpath : ∀ i i' : Fin k, i.val + 2 ≤ i'.val → ∀ j, A i j = 0 ∨ A i' j = 0)
    (d : ℕ) (hk : k < 2 ^ d) : DualTDLe A d Finset.univ := by
  have := path_main A hpath d k 0 (by omega) hk
  have e : ival k 0 k = Finset.univ := by
    ext i; simp [ival]
  rwa [e] at this

def pathE (Γ p : ℕ) (b : Fin Γ) (g : Fin 2) : Fin p ↪ Row Γ p :=
  ⟨fun r => Sum.inr (b, g, r.succ), by
    intro r r' h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.succ_inj] at h
    exact h.2.2⟩

@[simp] theorem pathE_apply (Γ p : ℕ) (b : Fin Γ) (g : Fin 2) (r : Fin p) :
    pathE Γ p b g r = Sum.inr (b, g, r.succ) := rfl

def Pset (Γ p : ℕ) (b : Fin Γ) (g : Fin 2) : Finset (Row Γ p) :=
  Finset.univ.map (pathE Γ p b g)

def blk (Γ p : ℕ) (b : Fin Γ) : Finset (Row Γ p) :=
  insert (Sum.inr (b, 0, 0)) (insert (Sum.inr (b, 1, 0)) (Pset Γ p b 0 ∪ Pset Γ p b 1))

theorem path_ok (Δ p Γ e : ℕ) (hp : p < 2 ^ e) (b : Fin Γ) (g : Fin 2) :
    DualTDLe (Bf Δ p Γ) e (Pset Γ p b g) := by
  have := path_td (fun (r : Fin p) c => Bf Δ p Γ (Sum.inr (b, g, r.succ)) c) ?_ e hp
  · exact td_transfer _ _ (pathE Γ p b g) id (fun i j => rfl) this
  intro r r' hrr c
  rcases c with ⟨b', _ | ⟨g', j⟩⟩
  · left; simp [Bf, Fin.succ_ne_zero]
  · by_cases hj : j.val = r.val ∨ j.val = r.val + 1
    · right
      simp only [Bf, G, if_false, Fin.val_succ, Nat.add_one_ne_zero, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · left
      simp only [Bf, G, if_false, Fin.val_succ, Nat.add_one_ne_zero, Fin.ext_iff]
      split_ifs <;> first | rfl | omega

theorem Bf_inr_other (Δ p Γ : ℕ) (b b' : Fin Γ) (g : Fin 2) (k : Fin (p + 1))
    (o : Option (Fin 2 × Fin (p + 1))) (h : b ≠ b') : Bf Δ p Γ (Sum.inr (b, g, k)) (b', o) = 0 := by
  rcases o with _ | ⟨g', j⟩ <;> simp [Bf, h]

theorem mem_blk {Γ p : ℕ} {b : Fin Γ} {x : Row Γ p} (hx : x ∈ blk Γ p b) :
    ∃ g k, x = Sum.inr (b, g, k) := by
  simp only [blk, Pset, pathE_apply, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
    Finset.mem_univ, true_and] at hx
  rcases hx with h | h | ⟨r, h⟩ | ⟨r, h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h.symm⟩
  · exact ⟨_, _, h.symm⟩

theorem blk_ok (Δ p Γ e : ℕ) (hp : p < 2 ^ e) (b : Fin Γ) :
    DualTDLe (Bf Δ p Γ) (e + 2) (blk Γ p b) := by
  have hU := union_of (Bf Δ p Γ) e _ _ ?_ ?_ (path_ok Δ p Γ e hp b 0) (path_ok Δ p Γ e hp b 1)
  · refine DualTDLe.remove (e + 1) _ _ ?_ (DualTDLe.remove e _ _ ?_ hU)
    · simp [Pset, pathE_apply, Fin.succ_ne_zero]
    · simp [Pset, pathE_apply, Fin.succ_ne_zero]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Pset, pathE_apply, Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', h⟩ := hx'
    simp at h
  · intro i hi i' hi' c
    simp only [Pset, pathE_apply, Finset.mem_map, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨r, rfl⟩ := hi
    obtain ⟨r', rfl⟩ := hi'
    rcases c with ⟨b', _ | ⟨g', j⟩⟩
    · left; simp [Bf, Fin.succ_ne_zero]
    · fin_cases g'
      · right; simp [Bf, Fin.succ_ne_zero]
      · left; simp [Bf, Fin.succ_ne_zero]

theorem univ_eq (Γ p : ℕ) :
    (Finset.univ : Finset (Row Γ p)) =
      insert (Sum.inl 0) (insert (Sum.inl 1) (Finset.univ.biUnion (blk Γ p))) := by
  ext x
  simp only [Finset.mem_univ, true_iff]
  rcases x with a | ⟨b, g, k⟩
  · fin_cases a <;> simp
  · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ?_⟩))
    cases k using Fin.cases with
    | zero => fin_cases g <;> simp [blk]
    | succ r =>
      fin_cases g
      · simp [blk, Pset, pathE_apply]
      · simp [blk, Pset, pathE_apply]

theorem td_Bf (Δ p Γ e : ℕ) (hp : p < 2 ^ e) :
    DualTDLe (Bf Δ p Γ) (e + 4) Finset.univ := by
  rw [univ_eq]
  have hB := biUnion_of (Bf Δ p Γ) (e + 2) (blk Γ p) ?_ ?_ (blk_ok Δ p Γ e hp) Finset.univ
  · refine DualTDLe.remove (e + 3) _ _ ?_ (DualTDLe.remove (e + 2) _ _ ?_ hB)
    · simp [blk, Pset, pathE_apply]
    · simp [blk, Pset, pathE_apply]
  · intro a b hab
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨g, k, rfl⟩ := mem_blk hx
    obtain ⟨g', k', h⟩ := mem_blk hx'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact hab h.1
  · intro a b hab i hi i' hi' c
    obtain ⟨g, k, rfl⟩ := mem_blk hi
    obtain ⟨g', k', rfl⟩ := mem_blk hi'
    rcases c with ⟨b', o⟩
    by_cases h : a = b'
    · subst h; right; exact Bf_inr_other Δ p Γ _ _ _ _ _ (Ne.symm hab)
    · left; exact Bf_inr_other Δ p Γ _ _ _ _ _ h

/-! ### Value functions -/

noncomputable def linE (c : ℝ) (x : ℝ) : EReal := if 0 ≤ x then ((c * x : ℝ) : EReal) else ⊤

theorem linE_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ linE c x := by
  unfold linE; split_ifs with h
  · exact_mod_cast mul_nonneg hc h
  · exact le_top

noncomputable def linSep {n : ℕ} (c : Fin n → ℝ) : SepConvexExt n where
  coord j x := if 0 ≤ x then ((c j * x : ℝ) : EReal) else ⊤
  no_bot j x := by
    split_ifs
    · exact EReal.coe_ne_bot _
    · simp
  convex_epi j := by
    have : {q : ℝ × ℝ | (if 0 ≤ q.1 then ((c j * q.1 : ℝ) : EReal) else ⊤) ≤ (q.2 : EReal)} =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ c j * q.1 ≤ q.2} := by
      ext q; simp only [Set.mem_setOf_eq]
      by_cases h : 0 ≤ q.1
      · rw [if_pos h, EReal.coe_le_coe_iff]; simp [h]
      · rw [if_neg h]; simp [h]
    rw [this]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · nlinarith

noncomputable def valueFnS {ρ τ : Type} [Fintype τ] (B : ρ → τ → ℤ) (φ : τ → ℝ → EReal)
    (rhs : ρ → ℤ) : EReal :=
  sInf {v | ∃ Y : τ → ℤ, (∀ r, ∑ c, B r c * Y c = rhs r) ∧ v = ∑ c, φ c (Y c)}

theorem valueFn_reindex {ρ τ : Type} [Fintype τ] {m n : ℕ} (eρ : ρ ≃ Fin m)
    (eτ : τ ≃ Fin n) (B : ρ → τ → ℤ) (φ : τ → ℝ → EReal) (f : SepConvexExt n)
    (hf : ∀ j x, f.coord j x = φ (eτ.symm j) x) (M : ℕ) (z : Fin m → ℤ) :
    valueFn (fun i j => B (eρ.symm i) (eτ.symm j)) f 0 M z =
      valueFnS B φ (fun r => (M : ℤ) * z (eρ r)) := by
  have hsum : ∀ (r : ρ) (X : Fin n → ℤ),
      ∑ j, B r (eτ.symm j) * X j = ∑ c, B r c * X (eτ c) := by
    intro r X
    rw [← Equiv.sum_comp eτ]; simp
  have heval : ∀ X : Fin n → ℤ, f.eval (castVec X) = ∑ c, φ c (X (eτ c)) := by
    intro X
    unfold SepConvexExt.eval
    rw [← Equiv.sum_comp eτ]; simp [hf, castVec]
  unfold valueFn valueFnS
  congr 1
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨fun c => X (eτ c), fun r => ?_, heval X⟩
    have := congrFun hX (eρ r)
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, nsmul_eq_mul,
      Equiv.symm_apply_apply, Pi.mul_apply, Pi.natCast_apply] at this
    rw [← hsum, this]
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨fun j => Y (eτ.symm j), ?_, ?_⟩
    · funext i
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply]
      have := hY (eρ.symm i)
      rw [hsum]; simp only [Equiv.symm_apply_apply]
      rw [this, Equiv.apply_symm_apply]
    · rw [heval]; simp

section core

variable (Δ p Γ L : ℕ)

def costS : Col Γ p → ℤ := fun c => if c.2 = some (0, 0) then (L : ℤ) ^ (Γ - 1 - c.1.val) else 0

theorem costS_nonneg (c : Col Γ p) : (0 : ℝ) ≤ (costS p Γ L c : ℝ) := by
  unfold costS; split_ifs <;> simp

def liftX (y : Fin Γ → ℤ) : Col Γ p → ℤ
  | (b, some (g, j)) => (Δ : ℤ) ^ (j : ℕ) * ((b.val + 1 : ℕ) : ℤ) ^ (g : ℕ) * y b
  | (b, none) => ((b.val + 1 : ℕ) : ℤ) ^ 2 * y b

noncomputable def f23 : SepConvexExt Γ := linSep (fun j : Fin Γ => (L : ℝ) ^ (Γ - 1 - j.val))

theorem coord_eq (b : Fin Γ) (x : ℝ) :
    (f23 Γ L).coord b x = linE (costS p Γ L (b, some (0, 0))) x := by
  simp [f23, linSep, linE, costS]

theorem eval_ge (X : Col Γ p → ℤ) :
    (f23 Γ L).eval (castVec (fun b => X (b, some (0, 0)))) ≤
      ∑ c, linE (costS p Γ L c) (X c) := by
  unfold SepConvexExt.eval
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [coord_eq p Γ L]
  exact Finset.single_le_sum (f := fun o => linE (costS p Γ L (b, o)) (X (b, o)))
    (fun o _ => linE_nonneg (costS_nonneg p Γ L _) _) (Finset.mem_univ (some (0, 0)))

theorem eval_lift (y : Fin Γ → ℤ) :
    ∑ c, linE (costS p Γ L c) (liftX Δ p Γ y c) = (f23 Γ L).eval (castVec y) := by
  unfold SepConvexExt.eval
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coord_eq p Γ L]
  have hx0 : liftX Δ p Γ y (b, some (0, 0)) = y b := by simp [liftX]
  by_cases hy : 0 ≤ y b
  · rw [Finset.sum_eq_single (some (0, 0))]
    · simp [castVec, hx0]
    · intro o _ ho
      have hnn : 0 ≤ liftX Δ p Γ y (b, o) := by
        rcases o with _ | ⟨g, j⟩ <;> simp only [liftX] <;> positivity
      have hc : costS p Γ L (b, o) = 0 := by simp [costS, ho]
      rw [hc]; simp [linE, hnn]
    · simp
  · have htop : linE (costS p Γ L (b, some (0, 0))) (castVec y b) = ⊤ := by
      simp [linE, castVec, hy]
    rw [htop]
    refine top_le_iff.1 ?_
    rw [← htop]
    have := Finset.single_le_sum (f := fun o => linE (costS p Γ L (b, o)) (liftX Δ p Γ y (b, o)))
      (fun o _ => linE_nonneg (costS_nonneg p Γ L _) _) (Finset.mem_univ (some (0, 0)))
    simpa [hx0, castVec] using this

theorem core (hN : ∀ b : Fin Γ, b.val + 1 < Δ ^ (p + 1)) (M : ℕ) (z : Fin 2 → ℤ) :
    valueFnS (Bf Δ p Γ) (fun c => linE (costS p Γ L c))
        (Sum.elim (fun a => (M : ℤ) * z a) (fun _ => 0)) =
      valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1))
        (f23 Γ L) 0 M z := by
  apply le_antisymm
  · apply le_sInf
    rintro v ⟨y, hy, rfl⟩
    have hy0 := congrFun hy 0
    have hy1 := congrFun hy 1
    simp only [Matrix.of_apply, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at hy0 hy1
    refine sInf_le ⟨liftX Δ p Γ y, fun r => ?_, (eval_lift Δ p Γ L y).symm⟩
    rcases r with a | ⟨b, g, k⟩
    · rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
      · rw [sum_inl0]; simp [liftX]
        rw [← hy0]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, Fin.val_one, Fin.isValue]; push_cast; ring
      · rw [sum_inl1]; simp [liftX]
        rw [← hy1]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, Fin.val_one, Fin.isValue]; push_cast; ring
    · rw [sum_inr]
      simp only [Sum.elim_inr]
      have := (gadget_iff Δ (b.val + 1) p (hN b) (fun j => liftX Δ p Γ y (b, some (g, j)))
        (liftX Δ p Γ y (outC b g))).2 ⟨fun j => by simp [liftX]; ring, by
          fin_cases g <;> simp [liftX, outC] <;> ring⟩ k
      exact this
  · apply le_sInf
    rintro v ⟨X, hX, rfl⟩
    have hg : ∀ b g, X (outC b g) = ((b.val + 1 : ℕ) : ℤ) * X (b, some (g, 0)) := by
      intro b g
      have := (gadget_iff Δ (b.val + 1) p (hN b) (fun j => X (b, some (g, j)))
        (X (outC b g))).1 (fun k => by
          have := hX (Sum.inr (b, g, k))
          rw [sum_inr] at this; simpa using this)
      exact this.2
    have hw : ∀ b, X (b, some (1, 0)) = ((b.val + 1 : ℕ) : ℤ) * X (b, some (0, 0)) := by
      intro b; simpa [outC] using hg b 0
    have hw' : ∀ b, X (b, none) = ((b.val + 1 : ℕ) : ℤ) ^ 2 * X (b, some (0, 0)) := by
      intro b; have := hg b 1; simp [outC] at this; rw [this, hw b]; push_cast; ring
    have h0 := hX (Sum.inl 0)
    have h1 := hX (Sum.inl 1)
    rw [sum_inl0] at h0
    rw [sum_inl1] at h1
    simp only [Sum.elim_inl] at h0 h1
    refine le_trans (sInf_le ⟨fun b => X (b, some (0, 0)), ?_, rfl⟩) (eval_ge p Γ L X)
    funext a
    simp only [Matrix.of_apply, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, zero_add, pow_one]
      rw [← h0]; exact Finset.sum_congr rfl fun b _ => (hw b).symm
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, Nat.reduceAdd]
      rw [← h1]; exact Finset.sum_congr rfl fun b _ => (hw' b).symm

end core

/-! ### Line transfer -/

def embL {ρ : Type} {m : ℕ} (eρ : ρ ≃ Fin m) (σ : ρ → Option (Fin 2)) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun y i := match σ (eρ.symm i) with | some a => y a | none => 0
  map_add' x y := by
    funext i; simp only [Pi.add_apply]
    rcases σ (eρ.symm i) with _ | a <;> simp
  map_smul' c x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rcases σ (eρ.symm i) with _ | a <;> simp

theorem embL_injective {ρ : Type} {m : ℕ} (eρ : ρ ≃ Fin m) (σ : ρ → Option (Fin 2))
    (hσ : ∀ a, ∃ r, σ r = some a) : Function.Injective (embL eρ σ) := by
  intro x y h
  funext a
  obtain ⟨r, hr⟩ := hσ a
  have := congrFun h (eρ r)
  simpa [embL, hr] using this

theorem line_transfer {ρ : Type} {m : ℕ} (eρ : ρ ≃ Fin m) (σ : ρ → Option (Fin 2))
    (hσ : ∀ a, ∃ r, σ r = some a)
    (h : (Fin m → ℤ) → EReal) (h2 : (Fin 2 → ℤ) → EReal)
    (hh : ∀ z : Fin 2 → ℤ,
      h (fun i => match σ (eρ.symm i) with | some a => z a | none => 0) = h2 z)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin m → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt h {z | castVec z ∈ Lline}) :
    ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt h2 {z | castVec z ∈ Lline} := by
  intro L2 hL2
  set E := embL eρ σ with hE
  have hinj := embL_injective eρ σ hσ
  have hdir : Module.finrank ℝ (L2.map E.toAffineMap).direction = 1 := by
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]
    rw [← (Submodule.equivMapOfInjective E hinj L2.direction).finrank_eq]
    exact hL2
  obtain ⟨F, hFc, hF⟩ := hconv _ hdir
  refine ⟨fun x => F (E x), ?_, ?_⟩
  · exact hFc.linear_preimage (E.prodMap LinearMap.id)
  · intro z hz
    have hcast : castVec (fun i => match σ (eρ.symm i) with | some a => z a | none => 0) =
        E (castVec z) := by
      funext i
      simp only [castVec, hE, embL, LinearMap.coe_mk, AddHom.coe_mk]
      rcases σ (eρ.symm i) with _ | a <;> simp
    have hmem : castVec (fun i => match σ (eρ.symm i) with | some a => z a | none => 0) ∈
        L2.map E.toAffineMap := by
      rw [hcast]
      exact AffineSubspace.mem_map.2 ⟨castVec z, hz, rfl⟩
    have := hF _ hmem
    rw [hcast] at this
    simp only
    rw [this, hh]

end IDPDilation.P24Aux

open FourBlockIP.FPT IDPDilation IDPDilation.P24Aux in
theorem solution (d Δ : ℕ) (hd : 5 ≤ d) (hΔ : 1 ≤ Δ) :
    ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (cost : Fin n → ℤ) (f : SepConvexExt n),
      (∀ i j, |A i j| ≤ (Δ : ℤ)) ∧ DualTDLe A d Finset.univ ∧
      (∀ (j : Fin n) (x : ℝ), f.coord j x = if 0 ≤ x then (((cost j : ℝ) * x : ℝ) : EReal) else ⊤) ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ Lline : AffineSubspace ℝ (Fin m → ℝ), Module.finrank ℝ Lline.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f 0 M) {z | castVec z ∈ Lline}) →
        (Finset.Icc 1 (Δ ^ (2 ^ (d - 5)) - 1)).lcm id ≤ M := by
  classical
  set p := 2 ^ (d - 5) - 1 with hp
  have hp1 : p + 1 = 2 ^ (d - 5) := Nat.sub_add_cancel Nat.one_le_two_pow
  set Γ := Δ ^ (p + 1) - 1 with hΓ
  set L := (Finset.Icc 1 Γ).lcm id with hL
  have hN : ∀ b : Fin Γ, b.val + 1 < Δ ^ (p + 1) := by
    intro b
    have : 1 ≤ Δ ^ (p + 1) := Nat.one_le_pow _ _ (by omega)
    have := b.isLt; omega
  let eρ := Fintype.equivFin (Row Γ p)
  let eτ := Fintype.equivFin (Col Γ p)
  let cost : Fin (Fintype.card (Col Γ p)) → ℤ := fun j => costS p Γ L (eτ.symm j)
  refine ⟨Fintype.card (Row Γ p), Fintype.card (Col Γ p),
    fun i j => Bf Δ p Γ (eρ.symm i) (eτ.symm j), cost,
    linSep (fun j => ((cost j : ℤ) : ℝ)), ?_, ?_, fun j x => rfl, ?_⟩
  · intro i j; exact Bf_abs Δ p Γ hΔ _ _
  · have h1 := td_Bf Δ p Γ (d - 5) (by omega)
    have h2 := td_transfer (Bf Δ p Γ) (fun i j => Bf Δ p Γ (eρ.symm i) (eτ.symm j))
      eρ.toEmbedding eτ.symm (fun i j => by simp) h1
    rw [Finset.map_univ_equiv] at h2
    exact td_mono _ h2 d (by omega)
  · intro M hM hconv
    have hΓ' : Δ ^ (2 ^ (d - 5)) - 1 = Γ := by rw [← hp1]
    rw [hΓ']
    refine period_lower_bound Γ (f23 Γ L) (fun j x => rfl) M hM ?_
    refine line_transfer eρ (fun r => Sum.elim some (fun _ => none) r)
      (fun a => ⟨Sum.inl a, rfl⟩) _ _ ?_ hconv
    intro z
    rw [valueFn_reindex eρ eτ (Bf Δ p Γ) (fun c => linE (costS p Γ L c)) _ (fun j x => rfl)]
    rw [← core Δ p Γ L hN M z]
    congr 1
    funext r
    rcases r with a | r <;> simp
