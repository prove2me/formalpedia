-- Prove2me | solution 1 for QACTC0.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:05:48.839147+00:00
-- url     : https://prove2.me/submissions/eb0afb85-d054-4902-8978-51ac02c3687b

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace T7

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev U1 := Matrix.unitaryGroup Bool ℂ

/-- The empty multi-qubit layer. -/
def emptyLayer : QACLayer V := ⟨∅, by simp, by simp⟩

lemma emptyLayer_matrix : (emptyLayer : QACLayer V).matrix = 1 := by
  simp [QACLayer.matrix, emptyLayer]

/-- A circuit as a list: initial one-qubit layer and (one-qubit layer, multi layer) pairs. -/
structure LC (V : Type) [Fintype V] [DecidableEq V] where
  L0 : V → U1
  pairs : List ((V → U1) × QACLayer V)

noncomputable def pm (p : (V → U1) × QACLayer V) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorLayer p.1 * p.2.matrix

noncomputable def LC.mat (c : LC V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (c.pairs.map pm).reverse.prod * tensorLayer c.L0

noncomputable def cnt (L : V → U1) : ℕ := (Finset.univ.filter fun v => L v ≠ 1).card

noncomputable def LC.gates (c : LC V) : ℕ :=
  (c.pairs.map (fun p => p.2.supp.card + cnt p.1)).sum + cnt c.L0

def LC.toQAC (c : LC V) : QACCircuit V c.pairs.length where
  oneQ := Fin.cons c.L0 (fun j => (c.pairs.get j).1)
  multi j := (c.pairs.get j).2

lemma LC.toQAC_matrix (c : LC V) : c.toQAC.matrix = c.mat := by
  unfold QACCircuit.matrix LC.mat LC.toQAC
  simp only [Fin.cons_succ, Fin.cons_zero]
  congr 3
  conv_rhs => rw [← List.ofFn_get c.pairs]
  rw [List.map_ofFn]
  rfl

lemma card_filter_prod {n : ℕ} (f : Fin (n + 1) → V → U1) :
    (Finset.univ.filter fun jv : Fin (n + 1) × V => f jv.1 jv.2 ≠ 1).card =
      ∑ j, cnt (f j) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [cnt, Finset.card_filter]

lemma LC.toQAC_gates (c : LC V) : gateCount c.toQAC = c.gates := by
  unfold gateCount LC.gates LC.toQAC
  simp only
  rw [card_filter_prod, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hR : (c.pairs.map (fun p => p.2.supp.card + cnt p.1)).sum =
      ∑ x, ((c.pairs.get x).2.supp.card + cnt (c.pairs.get x).1) := by
    conv_lhs => rw [← List.ofFn_get c.pairs]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hR, Finset.sum_add_distrib]
  ring

/-- A `QACCircuit` as a list circuit. -/
def ofQAC {d : ℕ} (C : QACCircuit V d) : LC V :=
  ⟨C.oneQ 0, List.ofFn fun j => (C.oneQ j.succ, C.multi j)⟩

lemma ofQAC_len {d : ℕ} (C : QACCircuit V d) : (ofQAC C).pairs.length = d := by
  simp [ofQAC]

lemma ofQAC_mat {d : ℕ} (C : QACCircuit V d) : (ofQAC C).mat = C.matrix := by
  unfold LC.mat ofQAC QACCircuit.matrix
  rw [List.map_ofFn]
  rfl

lemma ofQAC_gates {d : ℕ} (C : QACCircuit V d) : (ofQAC C).gates = gateCount C := by
  unfold LC.gates ofQAC gateCount
  rw [card_filter_prod, Fin.sum_univ_succ, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Finset.sum_add_distrib]
  ring

/-- Composition `c₂ ∘ c₁` separated by an empty layer. -/
def compL (c₂ c₁ : LC V) : LC V := ⟨c₁.L0, c₁.pairs ++ (c₂.L0, emptyLayer) :: c₂.pairs⟩

lemma compL_len (c₂ c₁ : LC V) : (compL c₂ c₁).pairs.length = c₁.pairs.length + 1 + c₂.pairs.length := by
  simp [compL]; ring

lemma compL_mat (c₂ c₁ : LC V) : (compL c₂ c₁).mat = c₂.mat * c₁.mat := by
  unfold LC.mat compL
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.prod_append,
    List.prod_cons, List.prod_nil, pm, emptyLayer_matrix, Matrix.mul_one, List.append_assoc,
    List.singleton_append]
  simp only [Matrix.mul_assoc]

lemma compL_gates (c₂ c₁ : LC V) : (compL c₂ c₁).gates = c₁.gates + c₂.gates := by
  unfold LC.gates compL
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, emptyLayer]
  simp
  ring

lemma tensorLayer_star (L : V → U1) :
    tensorLayer (fun v => star (L v)) = (tensorLayer L)ᴴ := by
  ext x y
  simp only [tensorLayer, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [Unitary.coe_star, Matrix.star_apply]

lemma layer_herm (L : QACLayer V) : (L.matrix)ᴴ = L.matrix := by
  unfold QACLayer.matrix
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply, star_prod]
  apply Finset.prod_congr rfl
  intro S _
  split_ifs <;> simp

/-- The adjoint circuit. -/
def adjAux : (V → U1) → List ((V → U1) × QACLayer V) → LC V
  | L0, [] => ⟨fun v => star (L0 v), []⟩
  | L0, p :: rest => ⟨(adjAux p.1 rest).L0, (adjAux p.1 rest).pairs ++ [(fun v => star (L0 v), p.2)]⟩

lemma adjAux_mat (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).mat = (LC.mat ⟨L0, ps⟩)ᴴ := by
  induction ps with
  | nil =>
    intro L0
    simp only [adjAux, LC.mat, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul]
    exact tensorLayer_star L0
  | cons p rest ih =>
    intro L0
    have h := ih p.1
    simp only [adjAux, LC.mat] at h ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [Matrix.mul_assoc, h]
    simp only [pm, Matrix.conjTranspose_mul, layer_herm, tensorLayer_star]
    simp only [Matrix.mul_assoc]

lemma cnt_star (L : V → U1) : cnt (fun v => star (L v)) = cnt L := by
  unfold cnt
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro h h'; apply h; rw [h', star_one]
  · intro h h'; apply h; rw [← star_star (L v), h', star_one]

lemma adjAux_gates (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).gates = LC.gates ⟨L0, ps⟩ := by
  induction ps with
  | nil => intro L0; simp [adjAux, LC.gates, cnt_star]
  | cons p rest ih =>
    intro L0
    have h := ih p.1
    simp only [adjAux, LC.gates] at h ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, cnt_star]
    omega

lemma adjAux_len (ps : List ((V → U1) × QACLayer V)) :
    ∀ L0 : V → U1, (adjAux L0 ps).pairs.length = ps.length := by
  induction ps with
  | nil => intro L0; simp [adjAux]
  | cons p rest ih => intro L0; simp [adjAux, ih]

lemma cnt_le (L : V → U1) : cnt L ≤ Fintype.card V := by
  unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)

lemma tensorLayer_mul (a b : V → U1) :
    tensorLayer a * tensorLayer b = tensorLayer (fun v => a v * b v) := by
  ext x y
  simp only [tensorLayer, Matrix.mul_apply, Matrix.of_apply, Submonoid.coe_mul]
  simp only [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

lemma tensorLayer_one : tensorLayer (fun _ : V => (1 : U1)) = 1 := by
  ext x y
  simp only [tensorLayer, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma tensorLayer_unitary (L : V → U1) :
    tensorLayer L ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, ← tensorLayer_star, tensorLayer_mul]
  simp only [Unitary.star_mul_self]
  exact tensorLayer_one

lemma layer_unitary (L : QACLayer V) : L.matrix ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, layer_herm]
  unfold QACLayer.matrix
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro S _
  split_ifs <;> simp

lemma circuit_unitary {d : ℕ} (C : QACCircuit V d) :
    C.matrix ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  unfold QACCircuit.matrix
  apply Submonoid.mul_mem _ _ (tensorLayer_unitary _)
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨j, rfl⟩ := hM
  exact Submonoid.mul_mem _ (tensorLayer_unitary _) (layer_unitary _)

noncomputable def Xm : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1

lemma Xm_unitary : Xm ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;> simp [Xm, Matrix.mul_apply, Matrix.star_apply]

noncomputable def Xu : U1 := ⟨Xm, Xm_unitary⟩

noncomputable def Zm : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then (if a then -1 else 1) else 0

lemma Zm_unitary : Zm ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;> simp [Zm, Matrix.mul_apply, Matrix.star_apply]

noncomputable def Zu : U1 := ⟨Zm, Zm_unitary⟩

def czAll (n : ℕ) : QACLayer (Fin (n + 1)) :=
  ⟨{Finset.univ}, by simp, by simp⟩

noncomputable def S0L (n : ℕ) : LC (Fin (n + 1)) := ⟨fun _ => Xu, [(fun _ => Xu, czAll n)]⟩

noncomputable def ZL (n : ℕ) : LC (Fin (n + 1)) := ⟨fun v => if v = Fin.last n then Zu else 1, []⟩

lemma tX_apply {n : ℕ} (x y : Fin (n + 1) → Bool) :
    tensorLayer (fun _ : Fin (n + 1) => Xu) x y = if y = (fun v => !x v) then 1 else 0 := by
  simp only [tensorLayer, Matrix.of_apply]
  by_cases h : y = fun v => !x v
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro v _
    rw [h]
    show Xm (x v) (!x v) = 1
    cases x v <;> simp [Xm]
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, y v ≠ !x v := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    show Xm (x v) (y v) = 0
    have : y v = x v := by cases hx : x v <;> cases hy : y v <;> simp_all
    simp [Xm, this]

lemma tX_act {n : ℕ} (w : (Fin (n + 1) → Bool) → ℂ) :
    tensorLayer (fun _ : Fin (n + 1) => Xu) *ᵥ w = fun x => w (fun v => !x v) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, tX_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma S0L_act {n : ℕ} (u : (Fin (n + 1) → Bool) → ℂ) :
    (S0L n).mat *ᵥ u = fun x => (if x = (fun _ => false) then -1 else 1) * u x := by
  simp only [S0L, LC.mat, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, Matrix.mul_one, pm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tX_act, tX_act]
  funext x
  unfold QACLayer.matrix czAll
  rw [Matrix.mulVec_diagonal]
  simp only [Finset.prod_singleton, Bool.not_not]
  congr 1
  by_cases hx : x = fun _ => false
  · rw [if_pos hx, if_pos (by intro v _; rw [hx]; rfl)]
  · rw [if_neg hx, if_neg]
    intro h
    apply hx
    funext v
    have := h v (Finset.mem_univ v)
    simpa using this

lemma ZL_act {n : ℕ} (u : (Fin (n + 1) → Bool) → ℂ) :
    (ZL n).mat *ᵥ u = fun x => (if x (Fin.last n) = true then -1 else 1) * u x := by
  funext x
  simp only [ZL, LC.mat, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul]
  simp only [Matrix.mulVec, dotProduct, tensorLayer, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n))]
    rw [Finset.prod_eq_one]
    · simp only [if_true, mul_one]
      show Zm (x (Fin.last n)) (x (Fin.last n)) = _
      cases x (Fin.last n) <;> simp [Zm]
    · intro v hv
      rw [if_neg (Finset.ne_of_mem_erase hv)]
      simp
  · intro y _ hy
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
      by_contra hc; push_neg at hc; exact hy (funext hc).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    by_cases hvl : v = Fin.last n
    · rw [if_pos hvl]
      show Zm (x v) (y v) = 0
      simp [Zm, hv]
    · rw [if_neg hvl]
      simp [hv]
  · simp

lemma S0L_gates (n : ℕ) : (S0L n).gates ≤ 2 * (n + 1) + 1 := by
  have h1 := cnt_le (fun _ : Fin (n + 1) => Xu)
  simp only [Fintype.card_fin] at h1
  simp only [S0L, LC.gates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, czAll,
    Finset.card_singleton]
  omega

lemma ZL_gates (n : ℕ) : (ZL n).gates ≤ n + 1 := by
  have h1 := cnt_le (fun v : Fin (n + 1) => if v = Fin.last n then Zu else 1)
  simp only [Fintype.card_fin] at h1
  simp only [ZL, LC.gates, List.map_nil, List.sum_nil]
  omega

/-- Splitting off the flag qubit. -/
def flagEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  invFun y := (fun i => y i.castSucc, y (Fin.last n))
  left_inv p := by
    obtain ⟨x, b⟩ := p
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

lemma dot_withFlag {n : ℕ} (ψ φ : (Fin n → Bool) → ℂ) (b b' : Bool) :
    star (withFlag ψ b) ⬝ᵥ withFlag φ b' = if b = b' then ∑ x, star (ψ x) * φ x else 0 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (flagEquiv n), Fintype.sum_prod_type]
  simp only [flagEquiv, Equiv.coe_fn_mk, Pi.star_apply, withFlag, Fin.snoc_last, Fin.snoc_castSucc]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro x _
    cases b <;> simp
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro x _
    cases b <;> cases b' <;> simp_all

lemma unit_dot {n : ℕ} (ψ : (Fin n → Bool) → ℂ) (h : IsUnitVec ψ) : ∑ x, star (ψ x) * ψ x = 1 := by
  have : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  rw [← this]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

lemma reflect_key {n : ℕ} (A : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ) (w : (Fin (n + 1) → Bool) → ℂ) :
    A *ᵥ ((S0L n).mat *ᵥ (Aᴴ *ᵥ w)) =
      w - (2 * (star (A *ᵥ basisVec (fun _ => false)) ⬝ᵥ w)) • (A *ᵥ basisVec (fun _ => false)) := by
  have hAA : A * Aᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA
    rwa [Matrix.star_eq_conjTranspose] at this
  have h1 : (S0L n).mat *ᵥ (Aᴴ *ᵥ w) =
      Aᴴ *ᵥ w - (2 * (Aᴴ *ᵥ w) (fun _ => false)) • basisVec (fun _ => false) := by
    rw [S0L_act]
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    by_cases hx : x = fun _ => false
    · subst hx; simp only [if_true]; ring
    · simp only [hx, if_false]; ring
  have h2 : (Aᴴ *ᵥ w) (fun _ => false) = star (A *ᵥ basisVec (fun _ => false)) ⬝ᵥ w := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, basisVec,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

lemma grover_step {n : ℕ} (A : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ) (g b : (Fin (n + 1) → Bool) → ℂ) (s c : ℝ)
    (hΨ : A *ᵥ basisVec (fun _ => false) = (s : ℂ) • g + (c : ℂ) • b)
    (hgg : star g ⬝ᵥ g = 1) (hbb : star b ⬝ᵥ b = 1) (hgb : star g ⬝ᵥ b = 0) (hbg : star b ⬝ᵥ g = 0)
    (hZg : (ZL n).mat *ᵥ g = g) (hZb : (ZL n).mat *ᵥ b = -b) (α β : ℝ) :
    (A * ((S0L n).mat * (Aᴴ * (ZL n).mat))) *ᵥ ((α : ℂ) • g + (β : ℂ) • b) =
      ((α * (1 - 2 * s ^ 2) + 2 * β * s * c : ℝ) : ℂ) • g +
        ((β * (2 * c ^ 2 - 1) - 2 * α * s * c : ℝ) : ℂ) • b := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZg, hZb, reflect_key A hA, hΨ]
  have hd : star ((s : ℂ) • g + (c : ℂ) • b) ⬝ᵥ ((α : ℂ) • g + (β : ℂ) • -b) =
      ((s * α - c * β : ℝ) : ℂ) := by
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_neg, hgg, hbb, hgb, hbg, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    push_cast
    ring
  rw [hd]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  push_cast
  ring

end T7

open T7

theorem solution :
    ∃ c₀ : ℕ, ∀ (n d k : ℕ) (V : QACCircuit (Fin (n + 1)) d) (ψ₀ ψ₁ : (Fin n → Bool) → ℂ),
      IsUnitVec ψ₀ → IsUnitVec ψ₁ →
      V.matrix *ᵥ basisVec (fun _ => false) =
        ((Real.sin (Real.pi / (4 * k + 2)) : ℝ) : ℂ) • withFlag ψ₀ false +
          ((Real.cos (Real.pi / (4 * k + 2)) : ℝ) : ℂ) • withFlag ψ₁ true →
      ∃ (D : ℕ) (C : QACCircuit (Fin (n + 1)) D),
        D ≤ c₀ * (d + 1) * (k + 1) ∧ qacSize C ≤ c₀ * (qacSize V + 1) * (k + 1) ∧
        C.matrix *ᵥ basisVec (fun _ => false) = withFlag ψ₀ false := by
  refine ⟨10, ?_⟩
  intro n d k V ψ₀ ψ₁ h0 h1 hV
  set θ : ℝ := Real.pi / (4 * k + 2) with hθ
  set g := withFlag ψ₀ false with hg
  set b := withFlag ψ₁ true with hb
  have hgg : star g ⬝ᵥ g = 1 := by rw [hg, dot_withFlag, if_pos rfl, unit_dot ψ₀ h0]
  have hbb : star b ⬝ᵥ b = 1 := by rw [hb, dot_withFlag, if_pos rfl, unit_dot ψ₁ h1]
  have hgb : star g ⬝ᵥ b = 0 := by rw [hg, hb, dot_withFlag, if_neg (by decide)]
  have hbg : star b ⬝ᵥ g = 0 := by rw [hg, hb, dot_withFlag, if_neg (by decide)]
  have hZg : (ZL n).mat *ᵥ g = g := by
    rw [ZL_act]; funext y; simp only [hg, withFlag]
    cases hy : y (Fin.last n) <;> simp
  have hZb : (ZL n).mat *ᵥ b = -b := by
    rw [ZL_act]; funext y; simp only [hb, withFlag, Pi.neg_apply]
    cases hy : y (Fin.last n) <;> simp
  -- the circuits
  set A := V.matrix with hA_def
  have hA := circuit_unitary V
  set cA := ofQAC V with hcA
  set cAd := adjAux cA.L0 cA.pairs with hcAd
  set cQ := compL cA (compL (S0L n) (compL cAd (ZL n))) with hcQ
  have hAd : cAd.mat = Aᴴ := by
    rw [hcAd, adjAux_mat]
    show (cA.mat)ᴴ = Aᴴ
    rw [hcA, ofQAC_mat]
  have hQmat : cQ.mat = A * ((S0L n).mat * (Aᴴ * (ZL n).mat)) := by
    rw [hcQ, compL_mat, compL_mat, compL_mat, hAd, hcA, ofQAC_mat]
  set cC : ℕ → LC (Fin (n + 1)) := fun j => (compL cQ)^[j] cA with hcC
  have hCmat : ∀ j, (cC j).mat = cQ.mat ^ j * A := by
    intro j
    induction j with
    | zero =>
      simp only [hcC, hcA, Function.iterate_zero, id, pow_zero, Matrix.one_mul, ofQAC_mat]
      exact hA_def.symm
    | succ j ih =>
      simp only [hcC] at ih ⊢
      rw [Function.iterate_succ_apply', compL_mat, ih, pow_succ', Matrix.mul_assoc]
  have hQlen : cQ.pairs.length = 2 * d + 4 := by
    rw [hcQ, compL_len, compL_len, compL_len, hcAd, adjAux_len, hcA, ofQAC_len]
    simp [S0L, ZL]
    ring
  have hClen : ∀ j, (cC j).pairs.length = d + j * (2 * d + 5) := by
    intro j
    induction j with
    | zero => simp [hcC, hcA, ofQAC_len]
    | succ j ih =>
      simp only [hcC] at ih ⊢
      rw [Function.iterate_succ_apply', compL_len, ih, hQlen]
      ring
  have hAg : cA.gates = gateCount V := by rw [hcA, ofQAC_gates]
  have hAdg : cAd.gates = gateCount V := by
    rw [hcAd, adjAux_gates]
    exact hAg
  have hQg : cQ.gates ≤ 3 * (n + 1) + 1 + 2 * gateCount V := by
    rw [hcQ, compL_gates, compL_gates, compL_gates, hAdg, hAg]
    have := S0L_gates n
    have := ZL_gates n
    omega
  have hCg : ∀ j, (cC j).gates = gateCount V + j * cQ.gates := by
    intro j
    induction j with
    | zero => simp [hcC, hAg]
    | succ j ih =>
      simp only [hcC] at ih ⊢
      rw [Function.iterate_succ_apply', compL_gates, ih]
      ring
  -- amplitude amplification
  have hstep := grover_step A hA g b (Real.sin θ) (Real.cos θ) hV hgg hbb hgb hbg hZg hZb
  have hiter : ∀ j : ℕ, cQ.mat ^ j *ᵥ (A *ᵥ basisVec (fun _ => false)) =
      ((Real.sin ((2 * j + 1) * θ) : ℝ) : ℂ) • g + ((Real.cos ((2 * j + 1) * θ) : ℝ) : ℂ) • b := by
    intro j
    induction j with
    | zero => simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul]; exact hV
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hQmat, hstep]
      have e1 : Real.sin ((2 * j + 1) * θ) * (1 - 2 * Real.sin θ ^ 2) +
          2 * Real.cos ((2 * j + 1) * θ) * Real.sin θ * Real.cos θ = Real.sin ((2 * ((j : ℕ) + 1 : ℕ) + 1) * θ) := by
        have : (2 * ((j : ℕ) + 1 : ℕ) + 1 : ℝ) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
        rw [this, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']
        ring
      have e2 : Real.cos ((2 * j + 1) * θ) * (2 * Real.cos θ ^ 2 - 1) -
          2 * Real.sin ((2 * j + 1) * θ) * Real.sin θ * Real.cos θ = Real.cos ((2 * ((j : ℕ) + 1 : ℕ) + 1) * θ) := by
        have : (2 * ((j : ℕ) + 1 : ℕ) + 1 : ℝ) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
        rw [this, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
        ring
      rw [e1, e2]
  have hk : (2 * (k : ℝ) + 1) * θ = Real.pi / 2 := by
    rw [hθ]
    have : (4 * (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(cC k).pairs.length, (cC k).toQAC, ?_, ?_, ?_⟩
  · rw [hClen k]
    nlinarith [Nat.zero_le (d * k)]
  · unfold qacSize
    rw [LC.toQAC_gates, hCg k, Fintype.card_fin]
    have := Nat.mul_le_mul_left k hQg
    nlinarith [Nat.zero_le (k * gateCount V), Nat.zero_le (k * n)]
  · rw [LC.toQAC_matrix, hCmat k, ← Matrix.mulVec_mulVec, hiter k, hk, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    simp
