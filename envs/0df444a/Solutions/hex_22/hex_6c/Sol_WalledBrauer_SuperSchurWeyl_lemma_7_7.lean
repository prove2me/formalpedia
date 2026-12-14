-- Prove2me | solution 1 for WalledBrauer.SuperSchurWeyl.lemma_7_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:31:59.036921+00:00
-- url     : https://prove2.me/submissions/58867789-a112-40cd-b340-58f06f4147af

import Mathlib
import Definitions.hex_7f.hex_95.Def_WalledBrauer_SuperSchurWeyl_Weights

open WalledBrauer.SuperSchurWeyl

namespace P2M_226c9379

open WalledBrauer.Blocks

/-! ### Arithmetic core -/

def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

lemma ind_mul (P : Prop) [Decidable P] (x : ℕ) : (if P then x else 0) = ind P * x := by
  unfold ind; split_ifs <;> simp

def Tf (N r b : ℕ) : ℕ := if b < r then 2 * N - 1 - b else b
def Bf (N r p : ℕ) : ℕ := if p < r then p else 2 * N - 1 - p

def cr4 (T B T' B' : ℕ) : ℕ :=
  ind (T < B ∧ T' < B' ∧ T < T' ∧ T' < B ∧ B < B') +
  ind (T < B ∧ B' < T' ∧ T < B' ∧ B' < B ∧ B < T') +
  ind (B < T ∧ T' < B' ∧ B < T' ∧ T' < T ∧ T < B') +
  ind (B < T ∧ B' < T' ∧ B < B' ∧ B' < T ∧ T < T')

def Gf (N r b p b' p' : ℕ) : ℕ :=
  (ind (¬ p < r) + ind (¬ b < r)) * ind (¬ b' < r) + ind (¬ p < r ∧ p < p') +
    ind (¬ b < r ∧ b < b') +
    ind (p < p' ∧ b' < b) + cr4 (Tf N r b) (Bf N r p) (Tf N r b') (Bf N r p')

def Hf (N r b p : ℕ) : ℕ :=
  ind (¬ b < r ∧ p < r ∧ Tf N r b < Bf N r p) + ind (p < r ∧ ¬ b < r ∧ Bf N r p < Tf N r b)

lemma diag (N r b p : ℕ) (_hb : b < N) (_hp : p < N) : Even (Gf N r b p b p + Hf N r b p) := by
  rw [Nat.even_iff]
  unfold Gf Hf cr4 Tf Bf ind
  by_cases h1 : b < r <;> by_cases h2 : p < r <;> simp [h1, h2] <;> (try split_ifs) <;> omega

lemma TB_iff (N r b p : ℕ) (hb : b < N) (hp : p < N) :
    Tf N r b < Bf N r p ↔ (¬ b < r ∧ ¬ p < r) := by
  unfold Tf Bf; split_ifs <;> omega

lemma BT_iff (N r b p : ℕ) (hb : b < N) (hp : p < N) :
    Bf N r p < Tf N r b ↔ ¬ (¬ b < r ∧ ¬ p < r) := by
  unfold Tf Bf; split_ifs <;> omega

lemma off_diag (N r b p b' p' : ℕ) (hb : b < N) (hp : p < N) (hb' : b' < N) (hp' : p' < N)
    (hbb : b ≠ b') (hpp : p ≠ p') : Even (Gf N r b p b' p' + Gf N r b' p' b p) := by
  rw [Nat.even_iff]
  unfold Gf cr4
  simp only [TB_iff N r b p hb hp, BT_iff N r b p hb hp, TB_iff N r b' p' hb' hp',
    BT_iff N r b' p' hb' hp']
  unfold Tf Bf ind
  rcases lt_or_gt_of_ne hpp with h5 | h5 <;> rcases lt_or_gt_of_ne hbb with h6 | h6 <;>
  by_cases h1 : b < r <;> by_cases h2 : p < r <;> by_cases h3 : b' < r <;> by_cases h4 : p' < r <;>
  simp [h1, h2, h3, h4, h5, h6, not_lt.mpr h5.le, not_lt.mpr h6.le] <;> (try split_ifs) <;> omega

/-- Pairing argument: a double sum whose symmetrised off-diagonal coefficients and diagonal
coefficients are even is even. -/
lemma even_pair {ι : Type*} [Fintype ι] [LinearOrder ι] (G : ι → ι → ℕ) (H w : ι → ℕ)
    (hw : ∀ i, w i * w i = w i) (hG : ∀ i j, i ≠ j → Even (G i j + G j i))
    (hD : ∀ i, Even (G i i + H i)) :
    Even (∑ i, ∑ j, G i j * (w i * w j) + ∑ i, H i * w i) := by
  classical
  have split : ∀ i j : ι, G i j * (w i * w j) =
      (if i < j then G i j * (w i * w j) else 0) + (if j < i then G i j * (w i * w j) else 0) +
        (if i = j then G i j * (w i * w j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne]; ring
    · subst h; rw [if_neg (lt_irrefl _), if_pos rfl]; ring
    · rw [if_neg (not_lt.mpr h.le), if_pos h, if_neg h.ne']; ring
  have hsum : ∑ i, ∑ j, G i j * (w i * w j) =
      ∑ i, ∑ j, (if i < j then (G i j + G j i) * (w i * w j) else 0) +
        ∑ i, G i i * (w i * w i) := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j]
    simp only [Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, (if j < i then G i j * (w i * w j) else 0) =
        ∑ i, ∑ j, (if i < j then G j i * (w i * w j) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have e2 : ∑ i, ∑ j, (if i = j then G i j * (w i * w j) else 0) = ∑ i, G i i * (w i * w i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]; simp
    rw [e1, e2, ← Finset.sum_add_distrib (s := Finset.univ)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum, add_assoc, ← Finset.sum_add_distrib]
  refine Even.add (Finset.even_sum _ fun i _ => Finset.even_sum _ fun j _ => ?_)
    (Finset.even_sum _ fun i _ => ?_)
  · split_ifs with h
    · exact (hG i j (ne_of_lt h)).mul_right _
    · exact ⟨0, rfl⟩
  · rw [hw, ← add_mul]
    exact (hD i).mul_right _

/-! ### Signs -/

lemma sgn_add (a b : ℕ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn; rw [pow_add]

lemma sgn_eq_of_even (u v : ℕ) (h : Even (u + v)) : sgn u = sgn v := by
  unfold sgn
  obtain ⟨k, hk⟩ := h
  have h1 : (-1 : ℂ) ^ u * (-1) ^ v = 1 := by
    rw [← pow_add, hk, ← two_mul, pow_mul]; norm_num
  have h2 : (-1 : ℂ) ^ v * (-1) ^ v = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ u = (-1) ^ u * ((-1) ^ v * (-1) ^ v) := by rw [h2, mul_one]
    _ = ((-1) ^ u * (-1) ^ v) * (-1) ^ v := by ring
    _ = (-1) ^ v := by rw [h1, one_mul]

/-! ### Diagrams -/

lemma flipNode_flipNode {N : ℕ} (r : ℕ) (x : Node N) : flipNode r (flipNode r x) = x := by
  rcases x with a | a <;> by_cases h : a.val < r <;> simp [flipNode, h]

def flipEquiv (N r : ℕ) : Node N ≃ Node N where
  toFun := flipNode r
  invFun := flipNode r
  left_inv := flipNode_flipNode r
  right_inv := flipNode_flipNode r

lemma permPairing_permPairing {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Node N) :
    permPairing σ (permPairing σ x) = x := by
  rcases x with a | a <;> simp [permPairing]

def fp {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) : Node N → Node N :=
  fun x => flipNode r (permPairing σ (flipNode r x))

lemma fp_brauer {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) : IsBrauerDiagram (fp r σ) := by
  intro x
  refine ⟨?_, ?_⟩
  · simp only [fp, flipNode_flipNode, permPairing_permPairing]
  · intro h
    have h2 : permPairing σ (flipNode r x) = flipNode r x := by
      have := congrArg (flipNode r) h
      simpa [fp, flipNode_flipNode] using this
    rcases hx : flipNode r x with a | a <;> rw [hx] at h2 <;> simp [permPairing] at h2

lemma fp_walled (r s : ℕ) (σ : Equiv.Perm (Fin (r + s))) : IsWalled r s (fp r σ) := by
  intro x
  rcases x with a | a
  · by_cases h1 : a.val < r
    · by_cases h2 : (σ a).val < r
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
    · by_cases h2 : (σ.symm a).val < r
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
  · by_cases h1 : a.val < r
    · by_cases h2 : (σ.symm a).val < r
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
    · by_cases h2 : (σ a).val < r
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]
      · simp [fp, flipNode, permPairing, h1, h2, Node.isNorth, Node.pos]

lemma ofPairing_val {r s : ℕ} (f : Node (r + s) → Node (r + s))
    (h : IsBrauerDiagram f ∧ IsWalled r s f) : (WalledDiagram.ofPairing f).1 = f := by
  have : WalledDiagram.ofPairing f = ⟨f, h⟩ := by
    unfold WalledDiagram.ofPairing
    exact dif_pos h
  rw [this]

lemma flipDiag_val (r s : ℕ) (σ : Equiv.Perm (Fin (r + s))) :
    (flipDiag r s σ).1 = fp r σ :=
  ofPairing_val (r := r) (s := s) (fp r σ) ⟨fp_brauer r σ, fp_walled r s σ⟩

variable {m n : ℕ}

lemma col_flip {N : ℕ} (r : ℕ) (a c : Fin N → Fin (m + n)) (u : Node N) :
    nodeColour c a (flipNode r u) = nodeColour (splice r c a) (splice r a c) u := by
  rcases u with b | b <;> by_cases h : b.val < r <;> simp [flipNode, nodeColour, splice, h]

lemma consistent_fp {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n)) :
    Consistent (fp r σ) c a ↔ Consistent (permPairing σ) (splice r c a) (splice r a c) := by
  constructor
  · intro h y
    have := h (flipNode r y)
    simp only [fp, flipNode_flipNode, col_flip] at this
    exact this
  · intro h x
    simp only [fp, col_flip]
    rw [h (flipNode r x), ← col_flip, flipNode_flipNode]

lemma consistent_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N → Fin (m + n)) :
    Consistent (permPairing σ) i j ↔ j = i ∘ σ := by
  constructor
  · intro h
    funext a
    have := h (Sum.inl a)
    simp only [permPairing, nodeColour] at this
    simp [this]
  · intro h x
    subst h
    rcases x with a | b
    · simp [permPairing, nodeColour]
    · simp [permPairing, nodeColour]

/-- inversion exponent -/
def invE (m : ℕ) {n N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N, if x < y ∧ σ.symm y < σ.symm x then par m (i x) * par m (i y) else 0

lemma wtExp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N → Fin (m + n)) :
    wtExp m (permPairing σ) i j = invE m σ i := by
  unfold wtExp invE
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, permPairing, bpos, isBottom, nodeColour]
  have h1 : ∀ a : Fin N, ¬ (2 * N - 1 - a.val < (σ a).val) := by
    intro a; have := (σ a).isLt; have := a.isLt; omega
  have h2 : ∀ b : Fin N, b.val < 2 * N - 1 - (σ.symm b).val := by
    intro b; have := (σ.symm b).isLt; have := b.isLt; omega
  simp only [h1, false_and, if_false, Finset.sum_const_zero, zero_add, Bool.false_eq_true,
    and_false, add_zero]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have hx := h2 x; have hy := h2 y
  have := (σ.symm x).isLt; have := (σ.symm y).isLt; have := y.isLt
  congr 1
  apply propext
  simp only [hx, hy, true_and, Fin.lt_def]
  omega

lemma sum_node {N : ℕ} {M : Type*} [AddCommMonoid M] (r : ℕ) (σ : Equiv.Perm (Fin N))
    (F : Node N → M) :
    ∑ x : Node N, F x =
      ∑ b : Fin N, (F (flipNode r (Sum.inl b)) + F (flipNode r (Sum.inr (σ b)))) := by
  rw [← (flipEquiv N r).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  exact (Equiv.sum_comp σ (fun p => F (flipNode r (Sum.inr p)))).symm

lemma bpos_t {N : ℕ} (r : ℕ) (b : Fin N) :
    bpos (flipNode r (Sum.inl b) : Node N) = Tf N r b.val := by
  by_cases h : b.val < r <;> simp [flipNode, Tf, bpos, h]

lemma bpos_b {N : ℕ} (r : ℕ) (p : Fin N) :
    bpos (flipNode r (Sum.inr p) : Node N) = Bf N r p.val := by
  by_cases h : p.val < r <;> simp [flipNode, Bf, bpos, h]

lemma isB_t {N : ℕ} (r : ℕ) (b : Fin N) :
    (isBottom (flipNode r (Sum.inl b) : Node N) = true) ↔ ¬ b.val < r := by
  by_cases h : b.val < r <;> simp [flipNode, isBottom, h]

lemma isB_b {N : ℕ} (r : ℕ) (p : Fin N) :
    (isBottom (flipNode r (Sum.inr p) : Node N) = true) ↔ p.val < r := by
  by_cases h : p.val < r <;> simp [flipNode, isBottom, h]

lemma fp_t {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (b : Fin N) :
    fp r σ (flipNode r (Sum.inl b)) = flipNode r (Sum.inr (σ b)) := by
  simp only [fp, flipNode_flipNode, permPairing]

lemma fp_b {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (b : Fin N) :
    fp r σ (flipNode r (Sum.inr (σ b))) = flipNode r (Sum.inl b) := by
  simp only [fp, flipNode_flipNode, permPairing, Equiv.symm_apply_apply]

lemma wtExp_fp {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n))
    (hc : splice r a c = splice r c a ∘ σ) :
    wtExp m (fp r σ) c a =
      ∑ b : Fin N, ∑ b' : Fin N, cr4 (Tf N r b) (Bf N r (σ b)) (Tf N r b') (Bf N r (σ b')) *
        (par m (splice r a c b) * par m (splice r a c b')) +
      ∑ b : Fin N, Hf N r b (σ b) * par m (splice r a c b) := by
  have col_t : ∀ b : Fin N, par m (nodeColour c a (flipNode r (Sum.inl b))) =
      par m (splice r a c b) := by
    intro b; rw [col_flip]; rfl
  have col_b : ∀ b : Fin N, par m (nodeColour c a (flipNode r (Sum.inr (σ b)))) =
      par m (splice r a c b) := by
    intro b; rw [col_flip]; simp only [nodeColour]; rw [hc]; rfl
  unfold wtExp
  congr 1
  · rw [sum_node r σ]
    simp_rw [sum_node r σ]
    simp only [fp_t, fp_b, bpos_t, bpos_b, col_t, col_b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [ind_mul, cr4]
    ring
  · rw [sum_node r σ]
    simp only [fp_t, fp_b, bpos_t, bpos_b, col_t, col_b, isB_t, isB_b]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ind_mul, Hf]
    ring

lemma invE_eq {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n))
    (hc : splice r a c = splice r c a ∘ σ) :
    invE m σ (splice r c a) = ∑ b : Fin N, ∑ b' : Fin N,
      ind ((σ b).val < (σ b').val ∧ b'.val < b.val) *
        (par m (splice r a c b) * par m (splice r a c b')) := by
  have hw : ∀ b, par m (splice r c a (σ b)) = par m (splice r a c b) := by
    intro b; rw [hc]; rfl
  unfold invE
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Equiv.symm_apply_apply, hw, Fin.lt_def]
  rw [ind_mul]

lemma rpar_a {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n))
    (hc : splice r a c = splice r c a ∘ σ) :
    rpar m r a = ∑ b : Fin N, ind (¬ (σ b).val < r) * par m (splice r a c b) := by
  unfold rpar
  rw [Finset.sum_filter]
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (σ b).val < r
  · simp [ind, h, not_le.mpr h]
  · have : splice r a c b = a (σ b) := by rw [hc]; simp [splice, h]
    simp [ind, h, not_lt.mp h, this]

lemma rpar_c {N : ℕ} (r : ℕ) (a c : Fin N → Fin (m + n)) :
    rpar m r c = ∑ b : Fin N, ind (¬ b.val < r) * par m (splice r a c b) := by
  unfold rpar
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b.val < r
  · simp [ind, h, not_le.mpr h]
  · simp [ind, h, not_lt.mp h, splice]

lemma rpp_a {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n))
    (hc : splice r a c = splice r c a ∘ σ) :
    rpp m r a = ∑ b : Fin N, ∑ b' : Fin N,
      ind (¬ (σ b).val < r ∧ (σ b).val < (σ b').val) *
        (par m (splice r a c b) * par m (splice r a c b')) := by
  unfold rpp
  rw [Finset.sum_filter]
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (σ b).val < r
  · simp [ind, h, not_le.mpr h]
  · have hb : splice r a c b = a (σ b) := by rw [hc]; simp [splice, h]
    rw [if_pos (not_lt.mp h), Finset.sum_filter]
    conv_lhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h' : (σ b).val < (σ b').val
    · have hb' : splice r a c b' = a (σ b') := by
        rw [hc]; simp only [Function.comp_apply, splice]; rw [if_neg (by omega)]
      have h'' : σ b < σ b' := h'
      rw [if_pos h'', hb, hb', ind, if_pos ⟨h, h'⟩, one_mul]
    · have h'' : ¬ σ b < σ b' := h'
      rw [if_neg h'', ind, if_neg (fun hh => h' hh.2), zero_mul]

lemma rpp_c {N : ℕ} (r : ℕ) (a c : Fin N → Fin (m + n)) :
    rpp m r c = ∑ b : Fin N, ∑ b' : Fin N,
      ind (¬ b.val < r ∧ b.val < b'.val) * (par m (splice r a c b) * par m (splice r a c b')) := by
  unfold rpp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b.val < r
  · simp [ind, h, not_le.mpr h]
  · rw [if_pos (not_lt.mp h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h' : b.val < b'.val
    · have hb : splice r a c b = c b := by simp [splice, h]
      have hb' : splice r a c b' = c b' := by simp only [splice]; rw [if_neg (by omega)]
      have h'' : b < b' := h'
      rw [if_pos h'', hb, hb', ind, if_pos ⟨h, h'⟩, one_mul]
    · have h'' : ¬ b < b' := h'
      rw [if_neg h'', ind, if_neg (fun hh => h' hh.2), zero_mul]

lemma par_mul_self (x : Fin (m + n)) : par m x * par m x = par m x := by
  unfold par; split_ifs <;> simp

lemma key {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) (a c : Fin N → Fin (m + n))
    (hc : splice r a c = splice r c a ∘ σ) :
    (rpar m r a + rpar m r c) * rpar m r c + rpp m r a + rpp m r c + invE m σ (splice r c a) +
        wtExp m (fp r σ) c a =
      ∑ b : Fin N, ∑ b' : Fin N, Gf N r b (σ b) b' (σ b') *
          (par m (splice r a c b) * par m (splice r a c b')) +
        ∑ b : Fin N, Hf N r b (σ b) * par m (splice r a c b) := by
  have e1 : (rpar m r a + rpar m r c) * rpar m r c = ∑ b : Fin N, ∑ b' : Fin N,
      (ind (¬ (σ b).val < r) + ind (¬ b.val < r)) * ind (¬ b'.val < r) *
        (par m (splice r a c b) * par m (splice r a c b')) := by
    rw [rpar_a r σ a c hc, rpar_c r a c, ← Finset.sum_add_distrib, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  rw [e1, rpp_a r σ a c hc, rpp_c r a c, invE_eq r σ a c hc, wtExp_fp r σ a c hc, ← add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  simp only [Gf]
  ring

end P2M_226c9379

open P2M_226c9379 in
theorem solution (m n r s : ℕ) (σ : Equiv.Perm (Fin (r + s))) :
    flipEnd m n r s (PhiDiag m n σ) = PsiDiag m n (flipDiag r s σ) := by
  ext a c
  have hL : flipEnd m n r s (PhiDiag m n σ) a c =
      sgn ((rpar m r a + rpar m r c) * rpar m r c + rpp m r a + rpp m r c) *
        wt m n (permPairing σ) (splice r c a) (splice r a c) := rfl
  have hR : PsiDiag m n (flipDiag r s σ) a c = wt m n (fp r σ) c a := by
    simp only [PsiDiag, diagMat, flipDiag_val, Matrix.of_apply]
  rw [hL, hR]
  unfold wt
  by_cases hcons : Consistent (permPairing σ) (splice r c a) (splice r a c)
  · rw [if_pos hcons, if_pos ((consistent_fp r σ a c).2 hcons)]
    have hc := (consistent_perm σ _ _).1 hcons
    rw [wtExp_perm, ← sgn_add]
    apply sgn_eq_of_even
    rw [key r σ a c hc]
    apply even_pair
    · intro b; exact par_mul_self _
    · intro b b' hbb
      exact off_diag _ r _ _ _ _ b.isLt (σ b).isLt b'.isLt (σ b').isLt
        (fun h => hbb (Fin.ext h)) (fun h => hbb (σ.injective (Fin.ext h)))
    · intro b
      exact diag _ r _ _ b.isLt (σ b).isLt
  · rw [if_neg hcons, if_neg (mt (consistent_fp r σ a c).1 hcons), mul_zero]
