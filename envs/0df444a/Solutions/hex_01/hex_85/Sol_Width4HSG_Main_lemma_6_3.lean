-- Prove2me | solution 1 for Width4HSG.Main.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:30:14.521205+00:00
-- url     : https://prove2.me/submissions/45e28a19-8a2c-4bf8-a52c-60f6d7ecd1ad

import Mathlib
import Definitions.hex_68.hex_4c.Def_Width4HSG_Main_LocalRepair

noncomputable section
open scoped BigOperators

namespace Width4HSG.Main
namespace L63

/-! ### Averages -/

lemma avg_add {α : Type} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  unfold average; rw [Finset.sum_add_distrib, add_div]

lemma avg_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  unfold average; rw [Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) :
    average (fun x => c * f x) = c * average f := by
  unfold average; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    average f ≤ average g := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

lemma avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  unfold average
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma avg_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    average (fun x => average (fun z => f x z)) = average (fun z => average (fun x => f x z)) := by
  unfold average
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

/-! ### Conditional folds -/

variable {d : ℕ}

def cf (g : Option (Fin 3) → Fin d → Option (Fin 3)) (a b : ℕ) (L : List (Fin d))
    (q : Option (Fin 3)) : Option (Fin 3) :=
  L.foldl (fun u t => if a ≤ t.val ∧ t.val < b then g u t else u) q

lemma cf_cons (g : Option (Fin 3) → Fin d → Option (Fin 3)) (a b : ℕ) (t : Fin d)
    (L : List (Fin d)) (q : Option (Fin 3)) :
    cf g a b (t :: L) q = cf g a b L (if a ≤ t.val ∧ t.val < b then g q t else q) := rfl

lemma cf_skip (g : Option (Fin 3) → Fin d → Option (Fin 3)) (a b : ℕ) (L : List (Fin d))
    (h : ∀ t ∈ L, ¬ (a ≤ t.val ∧ t.val < b)) (q : Option (Fin 3)) : cf g a b L q = q := by
  induction L generalizing q with
  | nil => rfl
  | cons t L ih =>
    rw [cf_cons, if_neg (h t (by simp))]
    exact ih (fun s hs => h s (by simp [hs])) q

lemma cf_congr_pred (g : Option (Fin 3) → Fin d → Option (Fin 3)) (a b a' b' : ℕ)
    (L : List (Fin d)) (h : ∀ t ∈ L, (a ≤ t.val ∧ t.val < b ↔ a' ≤ t.val ∧ t.val < b'))
    (q : Option (Fin 3)) : cf g a b L q = cf g a' b' L q := by
  induction L generalizing q with
  | nil => rfl
  | cons t L ih =>
    rw [cf_cons, cf_cons]
    have ht := h t (by simp)
    have : (if a ≤ t.val ∧ t.val < b then g q t else q) =
        (if a' ≤ t.val ∧ t.val < b' then g q t else q) := by
      by_cases h1 : a ≤ t.val ∧ t.val < b
      · rw [if_pos h1, if_pos (ht.1 h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (ht.2 h2))]
    rw [this]
    exact ih (fun s hs => h s (by simp [hs])) _

lemma cf_congr_g (g g' : Option (Fin 3) → Fin d → Option (Fin 3)) (a b : ℕ)
    (L : List (Fin d)) (h : ∀ t ∈ L, a ≤ t.val → t.val < b → ∀ u, g u t = g' u t)
    (q : Option (Fin 3)) : cf g a b L q = cf g' a b L q := by
  induction L generalizing q with
  | nil => rfl
  | cons t L ih =>
    rw [cf_cons, cf_cons]
    have : (if a ≤ t.val ∧ t.val < b then g q t else q) =
        (if a ≤ t.val ∧ t.val < b then g' q t else q) := by
      by_cases h1 : a ≤ t.val ∧ t.val < b
      · rw [if_pos h1, if_pos h1, h t (by simp) h1.1 h1.2]
      · rw [if_neg h1, if_neg h1]
    rw [this]
    exact ih (fun s hs => h s (by simp [hs])) _

lemma cf_split (g : Option (Fin 3) → Fin d → Option (Fin 3)) (a b c : ℕ) (hab : a ≤ b)
    (hbc : b ≤ c) (L : List (Fin d)) (hL : L.Pairwise (· < ·)) (q : Option (Fin 3)) :
    cf g a c L q = cf g b c L (cf g a b L q) := by
  induction L generalizing q with
  | nil => rfl
  | cons t L ih =>
    rw [List.pairwise_cons] at hL
    by_cases htb : t.val < b
    · rw [cf_cons, cf_cons g a b, cf_cons g b c,
        if_neg (show ¬ (b ≤ t.val ∧ t.val < c) by omega)]
      have : (if a ≤ t.val ∧ t.val < c then g q t else q) =
          (if a ≤ t.val ∧ t.val < b then g q t else q) := by
        by_cases h1 : a ≤ t.val
        · rw [if_pos ⟨h1, by omega⟩, if_pos ⟨h1, htb⟩]
        · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]
      rw [this]
      exact ih hL.2 _
    · have hge : ∀ s ∈ t :: L, b ≤ s.val := by
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · omega
        · have := hL.1 s hs
          rw [Fin.lt_def] at this
          omega
      rw [cf_skip g a b (t :: L) (fun s hs h => by have := hge s hs; omega) q]
      exact cf_congr_pred g a c b c (t :: L) (fun s hs => by
        have := hge s hs; constructor
        · rintro ⟨_, h2⟩; exact ⟨this, h2⟩
        · rintro ⟨_, h2⟩; exact ⟨by omega, h2⟩) q

/-! ### Live programs -/

variable {n : ℕ}

def gstep (P : LiveProgram n d) (x : P.free → Bool) (u : Option (Fin 3)) (t : Fin d) :
    Option (Fin 3) :=
  u.bind (P.step t ((P.read t).elim (P.fixed t) (P.bit x)))

lemma runFrom_eq (P : LiveProgram n d) (a b : ℕ) (q : Option (Fin 3)) (x : P.free → Bool) :
    P.runFrom a b q x = cf (gstep P x) a b (List.finRange d) q := by
  unfold LiveProgram.runFrom cf gstep
  rw [List.foldl_filter]
  congr 1
  funext u t
  simp

lemma runFrom_split (P : LiveProgram n d) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (q : Option (Fin 3)) (x : P.free → Bool) :
    P.runFrom a c q x = P.runFrom b c (P.runFrom a b q x) x := by
  rw [runFrom_eq, runFrom_eq, runFrom_eq]
  exact cf_split _ a b c hab hbc _ (List.pairwise_lt_finRange d) q

lemma runFrom_empty (P : LiveProgram n d) (a b : ℕ) (hab : b ≤ a)
    (q : Option (Fin 3)) (x : P.free → Bool) : P.runFrom a b q x = q := by
  rw [runFrom_eq]
  exact cf_skip _ a b _ (fun t _ h => by omega) q

lemma runFrom_congr (P : LiveProgram n d) (a b : ℕ) (q : Option (Fin 3)) (x y : P.free → Bool)
    (h : ∀ t : Fin d, a ≤ t.val → t.val < b → ∀ i, P.read t = some i → P.bit x i = P.bit y i) :
    P.runFrom a b q x = P.runFrom a b q y := by
  rw [runFrom_eq, runFrom_eq]
  apply cf_congr_g
  intro t _ h1 h2 u
  unfold gstep
  cases hr : P.read t with
  | none => rfl
  | some i => simp only [Option.elim]; rw [h t h1 h2 i hr]

lemma mem_free (P : LiveProgram n d) {t : Fin d} {i : Fin n} (h : P.read t = some i) :
    i ∈ P.free := by
  unfold LiveProgram.free
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨t, h⟩

lemma mem_block_iff (P : LiveProgram n d) (a b : ℕ) (i : Fin n) :
    i ∈ P.block a b ↔ ∃ t : Fin d, a ≤ t.val ∧ t.val < b ∧ P.read t = some i := by
  unfold LiveProgram.block
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma block_sub (P : LiveProgram n d) (a b : ℕ) : P.block a b ⊆ P.free := by
  intro i hi
  obtain ⟨t, -, -, ht⟩ := (mem_block_iff P a b i).1 hi
  exact mem_free P ht

lemma not_mem_block_late (P : LiveProgram n d) (a b : ℕ) {t : Fin d} {i : Fin n}
    (ht : b ≤ t.val) (h : P.read t = some i) : i ∉ P.block a b := by
  intro hi
  obtain ⟨t', -, h2, h3⟩ := (mem_block_iff P a b i).1 hi
  have := P.ordered t' t i i h3 h (by rw [Fin.lt_def]; omega)
  exact lt_irrefl _ this

lemma block_disj (P : LiveProgram n d) (a b a' b' : ℕ) (hb : b ≤ a') {i : Fin n}
    (h1 : i ∈ P.block a b) (h2 : i ∈ P.block a' b') : False := by
  obtain ⟨t', h4, h5, h6⟩ := (mem_block_iff P a' b' i).1 h2
  exact not_mem_block_late P a b (by omega) h6 h1

lemma bit_mem (P : LiveProgram n d) (x : P.free → Bool) {i : Fin n} (h : i ∈ P.free) :
    P.bit x i = x ⟨i, h⟩ := by
  unfold LiveProgram.bit
  rw [dif_pos h]

/-! ### Restriction and update -/

def restr (P : LiveProgram n d) (B : Finset (Fin n)) (x : P.free → Bool) : B → Bool :=
  fun i => P.bit x i.val

def upd (P : LiveProgram n d) (B : Finset (Fin n)) (x : P.free → Bool) (z : B → Bool) :
    P.free → Bool :=
  fun i => if h : i.val ∈ B then z ⟨i.val, h⟩ else x i

lemma restr_upd (P : LiveProgram n d) (B : Finset (Fin n)) (hB : B ⊆ P.free)
    (x : P.free → Bool) (z : B → Bool) : restr P B (upd P B x z) = z := by
  funext i
  unfold restr upd
  rw [bit_mem P _ (hB i.2)]
  simp

lemma upd_restr (P : LiveProgram n d) (B : Finset (Fin n)) (x : P.free → Bool) (z : B → Bool) :
    upd P B (upd P B x z) (restr P B x) = x := by
  funext i
  unfold upd restr
  by_cases h : i.val ∈ B
  · rw [dif_pos h, bit_mem P x i.2]
  · rw [dif_neg h, dif_neg h]

lemma bit_upd_out (P : LiveProgram n d) (B : Finset (Fin n)) (x : P.free → Bool)
    (z : B → Bool) {i : Fin n} (hi : i ∉ B) : P.bit (upd P B x z) i = P.bit x i := by
  by_cases hf : i ∈ P.free
  · rw [bit_mem P _ hf, bit_mem P _ hf]
    unfold upd
    rw [dif_neg hi]
  · unfold LiveProgram.bit
    rw [dif_neg hf, dif_neg hf]

def invol (P : LiveProgram n d) (B : Finset (Fin n)) (hB : B ⊆ P.free) :
    Equiv.Perm ((P.free → Bool) × (B → Bool)) :=
  Function.Involutive.toPerm (fun p => (upd P B p.1 p.2, restr P B p.1)) (by
    intro p
    simp only [restr_upd P B hB, upd_restr])

lemma avg_upd (P : LiveProgram n d) (B : Finset (Fin n)) (hB : B ⊆ P.free)
    (φ : (P.free → Bool) → ℝ) :
    average (fun x => average (fun z : B → Bool => φ (upd P B x z))) = average φ := by
  have key : ∑ p : (P.free → Bool) × (B → Bool), φ (upd P B p.1 p.2) =
      ∑ p : (P.free → Bool) × (B → Bool), φ p.1 :=
    Equiv.sum_comp (invol P B hB) (fun p => φ p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  unfold average
  rw [← Finset.sum_div, key]
  have hc : (Fintype.card (B → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.mul_sum]
  field_simp

/-- one interval: running `[a,b)` then `[b,d)` -/
lemma run_block (P : LiveProgram n d) (a b : ℕ) (s : Fin 3) (x : P.free → Bool) :
    P.runFrom a b (some s) x = P.blockExit a b s (restr P (P.block a b) x) := by
  unfold LiveProgram.blockExit
  apply runFrom_congr
  intro t h1 h2 i hr
  have hib : i ∈ P.block a b := (mem_block_iff P a b i).2 ⟨t, h1, h2, hr⟩
  have hif : i ∈ P.free := mem_free P hr
  rw [bit_mem P _ hif, bit_mem P _ hif]
  simp only [dif_pos hib]
  unfold restr
  rw [bit_mem P _ hif]

lemma U2 (P : LiveProgram n d) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) (s : Fin 3) :
    average (fun z : P.block a b → Bool => P.suffix b (P.blockExit a b s z)) =
      P.suffix a (some s) := by
  have hB := block_sub P a b
  have e1 : P.suffix a (some s) = average (fun x => indicator
      (P.runFrom b d (P.blockExit a b s (restr P (P.block a b) x)) x).isSome) := by
    unfold LiveProgram.suffix
    congr 1; funext x
    rw [runFrom_split P a b d hab hbd, run_block]
  rw [e1, ← avg_upd P (P.block a b) hB]
  simp only [restr_upd P _ hB]
  have e2 : ∀ x (z : P.block a b → Bool),
      P.runFrom b d (P.blockExit a b s z) (upd P (P.block a b) x z) =
        P.runFrom b d (P.blockExit a b s z) x := by
    intro x z
    apply runFrom_congr
    intro t h1 _ i hr
    exact bit_upd_out P _ x z (not_mem_block_late P a b h1 hr)
  simp only [e2]
  rw [avg_comm]
  rfl


/-! ### The repaired trajectory -/

section traj
variable {P : LiveProgram n d} {T : CheckpointPartition d}

def stepZ (R : LocalRepair P T) (j : Fin T.intervals)
    (z : P.block (T.cut j.castSucc).val (T.cut j.succ).val → Bool)
    (acc : Option (Fin 3) × ℕ) : Option (Fin 3) × ℕ :=
  match acc.1 with
  | none => acc
  | some s =>
    (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val s (R.repair j s z),
     acc.2 + R.charge j s z)

def stepFn (R : LocalRepair P T) (x : P.free → Bool) (acc : Option (Fin 3) × ℕ)
    (j : Fin T.intervals) : Option (Fin 3) × ℕ :=
  stepZ R j (restr P _ x) acc

lemma cost_eq (R : LocalRepair P T) (x : P.free → Bool) :
    R.cost x = ((List.finRange T.intervals).foldl (stepFn R x) (some P.start, 0)).2 := rfl

def acc (R : LocalRepair P T) (k : ℕ) (x : P.free → Bool) : Option (Fin 3) × ℕ :=
  ((List.finRange T.intervals).take k).foldl (stepFn R x) (some P.start, 0)

lemma acc_succ (R : LocalRepair P T) (k : ℕ) (hk : k < T.intervals) (x : P.free → Bool) :
    acc R (k + 1) x = stepFn R x (acc R k x) ⟨k, hk⟩ := by
  unfold acc
  rw [List.take_add_one, List.foldl_append]
  have : (List.finRange T.intervals)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hk)]
    simp
  rw [this]
  rfl

lemma acc_inv (R : LocalRepair P T) : ∀ k (hk : k ≤ T.intervals) (x : P.free → Bool),
    ∃ s ∈ R.allowed ⟨k, by omega⟩, (acc R k x).1 = some s := by
  intro k
  induction k with
  | zero => intro _ x; exact ⟨P.start, R.starts, rfl⟩
  | succ k ih =>
    intro hk x
    obtain ⟨s, hs, he⟩ := ih (by omega) x
    rw [acc_succ R k (by omega)]
    unfold stepFn stepZ
    rw [he]
    have hs' : s ∈ R.allowed (Fin.castSucc ⟨k, by omega⟩) := by simpa using hs
    obtain ⟨v, hv, hex⟩ := R.closes ⟨k, by omega⟩ s hs' (restr P _ x)
    refine ⟨v, by simpa using hv, ?_⟩
    simpa using hex

lemma cut_le (T : CheckpointPartition d) {j k : Fin (T.intervals + 1)} (h : j ≤ k) :
    (T.cut j).val ≤ (T.cut k).val := T.increasing.monotone h

lemma acc_upd (R : LocalRepair P T) : ∀ k (j : Fin T.intervals), k ≤ j.val →
    ∀ (x : P.free → Bool) (z : P.block (T.cut j.castSucc).val (T.cut j.succ).val → Bool),
    acc R k (upd P _ x z) = acc R k x := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro j hj x z
    have hk : k < T.intervals := by omega
    rw [acc_succ R k hk, acc_succ R k hk, ih j (by omega) x z]
    unfold stepFn
    congr 1
    funext i
    unfold restr
    apply bit_upd_out
    intro hi
    refine block_disj P _ _ _ _ ?_ i.2 hi
    apply cut_le
    rw [Fin.le_def]; simp; omega

end traj

section mainsec
variable {P : LiveProgram n d} {T : CheckpointPartition d}

lemma density_eq (P : LiveProgram n d) : P.density = P.suffix 0 (some P.start) := rfl

lemma main_ind (R : LocalRepair P T) (B : ℝ)
    (localBound : ∀ (j : Fin T.intervals) (s : Fin 3), s ∈ R.allowed j.castSucc →
      average (fun z => (R.charge j s z : ℝ)) ≤ B * average (R.gain j s)) :
    ∀ k (hk : k ≤ T.intervals), average (fun x => ((acc R k x).2 : ℝ)) ≤
      B * (average (fun x => P.suffix (T.cut ⟨k, by omega⟩).val (acc R k x).1) - P.density) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : (T.cut ⟨0, by omega⟩).val = 0 := by
      have : (⟨0, by omega⟩ : Fin (T.intervals + 1)) = 0 := rfl
      rw [this, T.first]; rfl
    show average (fun _ => ((0 : ℕ) : ℝ)) ≤
      B * (average (fun _ => P.suffix (T.cut ⟨0, by omega⟩).val (some P.start)) - P.density)
    rw [avg_const, avg_const, h0, density_eq]
    simp
  | succ k ih =>
    intro hk
    have hk' : k < T.intervals := by omega
    set j : Fin T.intervals := ⟨k, hk'⟩ with hj
    have hB := block_sub P (T.cut j.castSucc).val (T.cut j.succ).val
    have hab : (T.cut j.castSucc).val ≤ (T.cut j.succ).val :=
      cut_le T (Fin.castSucc_le_succ j)
    have hbd : (T.cut j.succ).val ≤ d := Nat.lt_succ_iff.1 (T.cut j.succ).isLt
    set s : (P.free → Bool) → Fin 3 := fun x => ((acc R k x).1).getD 0 with hsdef
    have hs : ∀ x, (acc R k x).1 = some (s x) ∧ s x ∈ R.allowed j.castSucc := by
      intro x
      obtain ⟨v, hv, he⟩ := acc_inv R k (by omega) x
      refine ⟨by rw [hsdef]; simp [he], ?_⟩
      have : s x = v := by rw [hsdef]; simp [he]
      rw [this]; exact hv
    have hsu : ∀ x (z : P.block (T.cut j.castSucc).val (T.cut j.succ).val → Bool),
        s (upd P _ x z) = s x := by
      intro x z
      rw [hsdef]; simp only
      rw [acc_upd R k j le_rfl x z]
    have hstep : ∀ x, acc R (k + 1) x =
        (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x)
          (R.repair j (s x) (restr P _ x)), (acc R k x).2 + R.charge j (s x) (restr P _ x)) := by
      intro x
      rw [acc_succ R k hk']
      unfold stepFn stepZ
      rw [(hs x).1]
    -- (A)
    have hA : average (fun x => (R.charge j (s x) (restr P _ x) : ℝ)) =
        average (fun x => average (fun z => (R.charge j (s x) z : ℝ))) := by
      rw [← avg_upd P _ hB (fun x => (R.charge j (s x) (restr P _ x) : ℝ))]
      simp only [hsu, restr_upd P _ hB]
    -- (B)
    have hBd : ∀ x, average (fun z => (R.charge j (s x) z : ℝ)) ≤
        B * average (fun z => P.suffix (T.cut j.succ).val
            (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x) (R.repair j (s x) z)))
          - B * P.suffix (T.cut j.castSucc).val (some (s x)) := by
      intro x
      have h1 := localBound j (s x) (hs x).2
      have h2 : average (R.gain j (s x)) =
          average (fun z => P.suffix (T.cut j.succ).val
            (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x) (R.repair j (s x) z)))
          - P.suffix (T.cut j.castSucc).val (some (s x)) := by
        unfold LocalRepair.gain
        rw [avg_sub, U2 P _ _ hab hbd]
      rw [h2, mul_sub] at h1
      exact h1
    -- (D)
    have hD : average (fun x => P.suffix (T.cut j.succ).val
          (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x)
            (R.repair j (s x) (restr P _ x)))) =
        average (fun x => average (fun z => P.suffix (T.cut j.succ).val
            (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x) (R.repair j (s x) z)))) := by
      rw [← avg_upd P _ hB (fun x => P.suffix (T.cut j.succ).val
          (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x)
            (R.repair j (s x) (restr P _ x))))]
      simp only [hsu, restr_upd P _ hB]
    -- (E)
    have hE : average (fun x => P.suffix (T.cut ⟨k, by omega⟩).val (acc R k x).1) =
        average (fun x => P.suffix (T.cut j.castSucc).val (some (s x))) := by
      congr 1; funext x; rw [(hs x).1]; rfl
    have hF : average (fun x => P.suffix (T.cut ⟨k + 1, by omega⟩).val (acc R (k + 1) x).1) =
        average (fun x => P.suffix (T.cut j.succ).val
          (P.blockExit (T.cut j.castSucc).val (T.cut j.succ).val (s x)
            (R.repair j (s x) (restr P _ x)))) := by
      congr 1; funext x; rw [hstep x]; rfl
    have hG : average (fun x => ((acc R (k + 1) x).2 : ℝ)) =
        average (fun x => ((acc R k x).2 : ℝ)) +
          average (fun x => (R.charge j (s x) (restr P _ x) : ℝ)) := by
      rw [← avg_add]; congr 1; funext x; rw [hstep x]; push_cast; rfl
    have hH := avg_mono hBd
    rw [avg_sub, avg_const_mul, avg_const_mul] at hH
    have ih' := ih (by omega)
    rw [hE, mul_sub] at ih'
    rw [hF, hD, hG, hA, mul_sub]
    linarith

theorem lemma_6_3' {n d : ℕ} (P : LiveProgram n d) (T : CheckpointPartition d)
    (R : LocalRepair P T) (B : ℝ)
    (localBound : ∀ (j : Fin T.intervals) (s : Fin 3), s ∈ R.allowed j.castSucc →
      average (fun z => (R.charge j s z : ℝ)) ≤ B * average (R.gain j s)) :
    average (fun x => (R.cost x : ℝ)) ≤ B * (1 - P.density) := by
  have h := main_ind R B localBound T.intervals le_rfl
  have hc : ∀ x, R.cost x = (acc R T.intervals x).2 := by
    intro x
    rw [cost_eq]; unfold acc
    rw [List.take_of_length_le (by simp)]
  have hl : (T.cut ⟨T.intervals, by omega⟩).val = d := by
    have : (⟨T.intervals, by omega⟩ : Fin (T.intervals + 1)) = Fin.last T.intervals := rfl
    rw [this, T.last]; rfl
  have h1 : ∀ x, P.suffix (T.cut ⟨T.intervals, by omega⟩).val (acc R T.intervals x).1 = 1 := by
    intro x
    obtain ⟨v, -, he⟩ := acc_inv R T.intervals le_rfl x
    rw [he, hl]
    unfold LiveProgram.suffix
    simp only [runFrom_empty P d d le_rfl]
    simp [indicator, avg_const]
  simp only [hc]
  simp only [h1, avg_const] at h
  exact h

end mainsec

end L63
end Width4HSG.Main

open Width4HSG.Main in
theorem solution {n d : ℕ} (P : LiveProgram n d) (T : CheckpointPartition d)
    (R : LocalRepair P T) (B : ℝ) (hB : 0 ≤ B)
    (localBound : ∀ (j : Fin T.intervals) (s : Fin 3), s ∈ R.allowed j.castSucc →
      average (fun z => (R.charge j s z : ℝ)) ≤ B * average (R.gain j s)) :
    average (fun x => (R.cost x : ℝ)) ≤ B * (1 - P.density) := by
  have _ := hB
  exact Width4HSG.Main.L63.lemma_6_3' P T R B localBound

