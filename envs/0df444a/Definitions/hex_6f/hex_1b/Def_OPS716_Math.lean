-- Prove2me | Definitions.hex_6f.hex_1b.Def_OPS716_Math
-- name    : OPS716_Math
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:10:31.176703+00:00
-- url     : https://prove2.me/theorems/6f1bcaf6-141b-550c-8377-240978ec223f
-- title:
--   Odd permutation sums: mathematical library (Lemmas 3.1–3.6, 4.1–4.2 and rank-minor algebra)
-- statement:
--   Library unit for the proof of Theorem 1.1 of *Fast Odd Permutation Sums in Characteristic Two*. It collects the purely mathematical results used by the algorithm: the minor expansion and vanishing of the odd permutation sum $\Phi$ and its gradient at low rank (Lemma 3.1), the crossed-sum trace decomposition over dyadic interval splits (Lemma 3.2), the Boolean border identity (Lemma 3.5), the invertible value and gradient formulas $\Phi = \Delta(S+T)$ and  = \Delta\, BCB + (\Phi+\Delta)B$ (Propositions 4.1–4.2), and the algebra of rank-minor results (block inverses, rank and border invertibility).
--
--   **Formalization Note** Everything is stated for matrices given as functions on $\mathbb N\times\mathbb N$ where convenient; the unit is self-contained apart from the mission's platform definitions.
-- source:
--   Fast Odd Permutation Sums in Characteristic Two (mission 716 paper), Sections 3-4 and Theorem 1.1

import Definitions.hex_a7.hex_c4.Def_OddPermSum_Evaluation_gradient
import Definitions.hex_f6.hex_27.Def_OddPermSum_Evaluation_achievedExponent
import Definitions.hex_84.hex_04.Def_OddPermSum_Evaluation_border
import Definitions.hex_50.hex_2c.Def_OddPermSum_Evaluation_crossedSum
import Definitions.hex_04.hex_ea.Def_OddPermSum_Evaluation_intervalSplits
import Definitions.hex_8f.hex_c7.Def_OddPermSum_Evaluation_dyadicPadding
import Definitions.hex_77.hex_e3.Def_OddPermSum_Evaluation_gradientCoefficient

section
set_option autoImplicit false

open Finset

namespace OPS
open OddPermSum.Evaluation

noncomputable def uncrossedSum {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ l < k then A i k * B k i * A j l * B l j else 0

def nat2 {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : ℕ → ℕ → R :=
  fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

structure RMRes (F : Type*) where
  r : ℕ
  rows : ℕ → ℕ
  cols : ℕ → ℕ
  inv : ℕ → ℕ → F
  det : F

structure RMValid {F : Type*} [Field F] (A : ℕ → ℕ → F) (m c : ℕ) (R : RMRes F) : Prop where
  r_le_m : R.r ≤ m
  r_le_c : R.r ≤ c
  rows_lt : ∀ a < R.r, R.rows a < m
  cols_lt : ∀ a < R.r, R.cols a < c
  rows_inj : ∀ a < R.r, ∀ b < R.r, R.rows a = R.rows b → a = b
  cols_inj : ∀ a < R.r, ∀ b < R.r, R.cols a = R.cols b → a = b
  mul_inv : ∀ a < R.r, ∀ b < R.r,
    ∑ k ∈ range R.r, A (R.rows a) (R.cols k) * R.inv k b = if a = b then 1 else 0
  inv_mul : ∀ a < R.r, ∀ b < R.r,
    ∑ k ∈ range R.r, R.inv a k * A (R.rows k) (R.cols b) = if a = b then 1 else 0
  det_eq : Matrix.det (fun a b : Fin R.r => A (R.rows a) (R.cols b)) = R.det
  span : ∀ i < m, ∃ coef : ℕ → F, ∀ j < c, A i j = ∑ a ∈ range R.r, coef a * A (R.rows a) j

def trTerm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) : R :=
  let s := 2 ^ (h - a - 1)
  let t := 2 ^ (h - b - 1)
  ∑ i ∈ range s, ∑ j ∈ range s, ∑ l ∈ range t, ∑ k ∈ range t,
    A (2*x*s + i) ((2*y+1)*t + k) * B ((2*y+1)*t + k) ((2*x+1)*s + j) *
      A ((2*x+1)*s + j) (2*y*t + l) * B (2*y*t + l) (2*x*s + i)

end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS.MA
open OddPermSum.Evaluation

theorem pderiv_prod {σ R ι : Type*} [CommRing R] [DecidableEq ι] (v : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (∏ h ∈ s, f h) =
      ∑ h ∈ s, (∏ h' ∈ s.erase h, f h') * MvPolynomial.pderiv v (f h) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, MvPolynomial.pderiv_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro h hh
      have : a ≠ h := fun e => ha (e ▸ hh)
      rw [erase_insert_of_ne this, prod_insert (fun e => ha (mem_of_mem_erase e))]; ring

theorem gradient_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    gradient A j i = ∑ π : Equiv.Perm (Fin n),
      if Equiv.Perm.sign π = -1 ∧ π i = j then ∏ h ∈ univ.erase i, A h (π h) else 0 := by
  classical
  unfold OddPermSum.Evaluation.gradient oddPolynomial
  rw [map_sum, map_sum]; apply sum_congr rfl; intro π _
  by_cases hs : Equiv.Perm.sign π = -1
  · simp only [hs, if_true, true_and]
    rw [pderiv_prod, sum_eq_single i]
    · rw [MvPolynomial.pderiv_X]
      by_cases hij : π i = j
      · simp [hij, Pi.single_apply]
      · have : (i, π i) ≠ (i, j) := by simp [hij]
        simp [hij, Pi.single_apply, this]
    · intro h _ hne
      rw [MvPolynomial.pderiv_X]
      have : (h, π h) ≠ (i, j) := by simp [hne]
      simp [Pi.single_apply, this]
    · simp
  · simp [hs]

theorem oddPolynomial_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1) :
    oddPolynomial R n = 0 := by
  unfold oddPolynomial
  apply sum_eq_zero; intro π _
  have : π = 1 := by
    ext x; have : Subsingleton (Fin n) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h | h <;> subst h <;> infer_instance
    exact congrArg Fin.val (Subsingleton.elim _ _)
  subst this; simp

theorem rank_updateRow_le {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (i : Fin n) (v : Fin n → F) : (A.updateRow i v).rank ≤ A.rank + 1 := by
  have hdecomp : A.updateRow i v = A + Matrix.vecMulVec (Pi.single i 1) (v - A i) := by
    ext a b
    by_cases h : a = i
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.updateRow_ne h, Matrix.vecMulVec_apply, Pi.single_apply, h]
  rw [hdecomp]
  have h1 := Matrix.rank_vecMulVec_le (Pi.single i (1:F)) (v - A i)
  unfold Matrix.rank at *
  rw [Matrix.mulVecLin_add]
  set f := A.mulVecLin
  set g := (Matrix.vecMulVec (Pi.single i (1:F)) (v - A i)).mulVecLin
  have e1 : Module.finrank F (LinearMap.range (f + g)) ≤ Module.finrank F (LinearMap.range f ⊔ LinearMap.range g : Submodule F (Fin n → F)) :=
    Submodule.finrank_mono (LinearMap.range_add_le _ _)
  have e2 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range f) (LinearMap.range g)
  omega

theorem perm_sum_bij {R : Type*} [CommRing R] {n m : ℕ} (I J : Finset (Fin n)) (hI : I.card = m)
    (hJ : J.card = m) (i j k l : Fin n) (hIc : ∀ h, h ∉ I ↔ (h = i ∨ h = j))
    (hJc : ∀ y, y ∉ J ↔ (y = k ∨ y = l)) (hij : i ≠ j) (hkl : k ≠ l)
    (A : Matrix (Fin n) (Fin n) R) :
    ∑ σ : Equiv.Perm (Fin m), ∏ a, A (I.orderEmbOfFin hI (σ a)) (J.orderEmbOfFin hJ a) =
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => π i = k ∧ π j = l),
        ∏ h ∈ I, A h (π h) := by
  classical
  set isoI := I.orderIsoOfFin hI with hisoI
  set isoJ := J.orderIsoOfFin hJ with hisoJ
  have hiI : i ∉ I := (hIc i).2 (Or.inl rfl)
  have hjI : j ∉ I := (hIc j).2 (Or.inr rfl)
  have hkJ : k ∉ J := (hJc k).2 (Or.inl rfl)
  have hlJ : l ∉ J := (hJc l).2 (Or.inr rfl)
  let g : Equiv.Perm (Fin m) → Fin n → Fin n := fun σ h =>
    if hh : h ∈ I then (isoJ (σ.symm (isoI.symm ⟨h, hh⟩)) : Fin n) else if h = i then k else l
  have gI : ∀ σ h (hh : h ∈ I), g σ h = (isoJ (σ.symm (isoI.symm ⟨h, hh⟩)) : Fin n) := by
    intro σ h hh; simp only [g, dif_pos hh]
  have gJ : ∀ σ h (hh : h ∈ I), g σ h ∈ J := by
    intro σ h hh; rw [gI σ h hh]; exact (isoJ _).2
  have gi : ∀ σ, g σ i = k := by intro σ; simp [g, hiI]
  have gj : ∀ σ, g σ j = l := by intro σ; simp [g, hjI, Ne.symm hij]
  have gnot : ∀ σ h, h ∉ I → g σ h ∉ J := by
    intro σ h hh
    rcases (hIc h).1 hh with rfl | rfl
    · rw [gi]; exact hkJ
    · rw [gj]; exact hlJ
  have ginj : ∀ σ, Function.Injective (g σ) := by
    intro σ h1 h2 he
    by_cases h1I : h1 ∈ I <;> by_cases h2I : h2 ∈ I
    · rw [gI σ h1 h1I, gI σ h2 h2I] at he
      have e1 := isoJ.injective (Subtype.ext he)
      have e2 := isoI.symm.injective (σ.symm.injective e1)
      exact congrArg Subtype.val e2
    · exact absurd (he ▸ gJ σ h1 h1I) (gnot σ h2 h2I)
    · exact absurd (he.symm ▸ gJ σ h2 h2I) (gnot σ h1 h1I)
    · rcases (hIc h1).1 h1I with rfl | rfl <;> rcases (hIc h2).1 h2I with rfl | rfl
      · rfl
      · rw [gi, gj] at he; exact absurd he hkl
      · rw [gi, gj] at he; exact absurd he.symm hkl
      · rfl
  have hiso : ∀ (b : Fin m) (hb : I.orderEmbOfFin hI b ∈ I),
      isoI.symm ⟨I.orderEmbOfFin hI b, hb⟩ = b := by
    intro b hb
    have : (⟨I.orderEmbOfFin hI b, hb⟩ : {x // x ∈ I}) = isoI b := Subtype.ext rfl
    rw [this, OrderIso.symm_apply_apply]
  have gE : ∀ σ (b : Fin m), g σ (I.orderEmbOfFin hI b) = J.orderEmbOfFin hJ (σ.symm b) := by
    intro σ b
    rw [gI σ _ (I.orderEmbOfFin_mem hI b), hiso]; rfl
  have hisoJ' : ∀ (b : Fin m) (hb : J.orderEmbOfFin hJ b ∈ J),
      isoJ.symm ⟨J.orderEmbOfFin hJ b, hb⟩ = b := by
    intro b hb
    have : (⟨J.orderEmbOfFin hJ b, hb⟩ : {x // x ∈ J}) = isoJ b := Subtype.ext rfl
    rw [this, OrderIso.symm_apply_apply]
  have memJ : ∀ π : Equiv.Perm (Fin n), (π i = k ∧ π j = l) →
      ∀ b : Fin m, π (I.orderEmbOfFin hI b) ∈ J := by
    intro π hπ' b
    by_contra hb
    have hnI := I.orderEmbOfFin_mem hI b
    rcases (hJc _).1 hb with e | e
    · rw [← hπ'.1] at e; exact hiI (π.injective e ▸ hnI)
    · rw [← hπ'.2] at e; exact hjI (π.injective e ▸ hnI)
  let τ : (π : Equiv.Perm (Fin n)) → (π i = k ∧ π j = l) → Fin m → Fin m :=
    fun π hπ b => isoJ.symm ⟨π (I.orderEmbOfFin hI b), memJ π hπ b⟩
  have τinj : ∀ π hπ, Function.Injective (τ π hπ) := by
    intro π hπ b1 b2 he
    have := congrArg Subtype.val (isoJ.symm.injective he)
    exact (I.orderEmbOfFin hI).injective (π.injective this)
  have τspec : ∀ π hπ b, J.orderEmbOfFin hJ (τ π hπ b) = π (I.orderEmbOfFin hI b) := by
    intro π hπ b
    show ((isoJ (isoJ.symm ⟨π (I.orderEmbOfFin hI b), memJ π hπ b⟩) : {x // x ∈ J}) : Fin n) = _
    rw [OrderIso.apply_symm_apply]
  have prodI : ∀ f : Fin n → R, ∏ h ∈ I, f h = ∏ b : Fin m, f (I.orderEmbOfFin hI b) := by
    intro f
    rw [← Finset.prod_coe_sort, ← Equiv.prod_comp isoI.toEquiv]; rfl
  symm
  refine Finset.sum_bij' (fun π hπ => (Equiv.ofBijective (τ π (mem_filter.1 hπ).2)
      (Finite.injective_iff_bijective.1 (τinj π (mem_filter.1 hπ).2))).symm)
    (fun σ _ => Equiv.ofBijective (g σ) (Finite.injective_iff_bijective.1 (ginj σ))) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; exact mem_univ _
  · intro σ _
    simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply]
    exact ⟨gi σ, gj σ⟩
  · intro π hπ
    have hπ' : π i = k ∧ π j = l := (mem_filter.1 hπ).2
    ext h
    simp only [Equiv.ofBijective_apply]
    by_cases hh : h ∈ I
    · obtain ⟨b, hb⟩ : ∃ b, isoI b = ⟨h, hh⟩ := isoI.surjective _
      have hbe : I.orderEmbOfFin hI b = h := congrArg Subtype.val hb
      rw [← hbe, gE, Equiv.symm_symm, Equiv.ofBijective_apply, τspec π hπ']
    · rcases (hIc h).1 hh with rfl | rfl
      · rw [gi, hπ'.1]
      · rw [gj, hπ'.2]
  · intro σ _
    apply Equiv.ext; intro b
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    apply (J.orderEmbOfFin hJ).injective
    rw [τspec _ ⟨gi σ, gj σ⟩, Equiv.ofBijective_apply, gE, Equiv.symm_apply_apply]
  · intro π hπ
    have hπ' : π i = k ∧ π j = l := (mem_filter.1 hπ).2
    set σ := (Equiv.ofBijective (τ π hπ') (Finite.injective_iff_bijective.1 (τinj π hπ'))).symm
    rw [prodI, ← Equiv.prod_comp σ (fun b => A (I.orderEmbOfFin hI b) (π (I.orderEmbOfFin hI b)))]
    apply prod_congr rfl; intro a _
    congr 1
    rw [← τspec π hπ']
    congr 1
    show τ π hπ' (σ a) = a
    have : τ π hπ' (σ a) = (Equiv.ofBijective (τ π hπ') (Finite.injective_iff_bijective.1 (τinj π hπ'))) (σ a) := rfl
    rw [this, Equiv.apply_symm_apply]

theorem odd_indicator {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (if Equiv.Perm.sign π = -1 then (1 : R) else 0) =
      ∑ i, ∑ j, if i < j ∧ π j < π i then (1 : R) else 0 := by
  set N : ℕ := ∑ i, ∑ j, if i < j ∧ π j < π i then 1 else 0 with hN
  have hsign : Equiv.Perm.sign π = (-1) ^ N := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, hN, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro i _
    rw [← prod_pow_eq_pow_sum]
    rw [← prod_filter_mul_prod_filter_not univ (fun j => i < j)]
    have h2 : ∏ j ∈ univ.filter (fun j => ¬ i < j),
        ((-1 : ℤˣ) ^ (if i < j ∧ π j < π i then 1 else 0)) = 1 := by
      apply prod_eq_one; intro j hj; simp at hj; simp [not_lt.2 hj]
    rw [h2, mul_one]
    have : univ.filter (fun j => i < j) = Ioi i := by ext; simp
    rw [this]; apply prod_congr rfl; intro j hj
    have hij : i < j := by simpa using hj
    have hne : π i ≠ π j := fun e => (ne_of_lt hij) (π.injective e)
    by_cases h : π i < π j
    · simp [h, hij, not_lt.2 h.le]
    · have : π j < π i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
      simp [h, hij, this]
  have hR : ((N : ℕ) : R) = ∑ i, ∑ j, if i < j ∧ π j < π i then (1 : R) else 0 := by
    rw [hN]; push_cast; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [← hR, hsign]
  have hiff := neg_one_pow_eq_neg_one_iff_odd (R := ℤˣ) (n := N) (by decide)
  rcases Nat.even_or_odd N with h | h
  · rw [if_neg (fun e => Nat.not_odd_iff_even.2 h (hiff.1 e)),
      natCast_eq_zero_of_even_of_two_eq_zero h (CharTwo.two_eq_zero)]
  · rw [if_pos (hiff.2 h), natCast_eq_one_of_odd_of_two_eq_zero h (CharTwo.two_eq_zero)]
theorem phi_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]; apply sum_congr rfl; intro π _
  split_ifs <;> simp

theorem card_compl_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (univ \ ({i, j} : Finset (Fin n))).card = n - 2 := by
  rw [Finset.card_univ_sdiff, Finset.card_pair hij, Fintype.card_fin]

theorem complementaryMinor_eq {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    complementaryMinor A i j k l = ∑ π : Equiv.Perm (Fin n),
      if π i = k ∧ π j = l then ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) else 0 := by
  classical
  unfold complementaryMinor
  have hc : (univ \ ({k, l} : Finset (Fin n))).card = (univ \ ({i, j} : Finset (Fin n))).card := by
    rw [card_compl_pair _ _ hij, card_compl_pair _ _ hkl]
  simp only
  rw [dif_pos hc]
  unfold orderedMinor
  rw [Matrix.det_apply]
  have hs : ∀ σ : Equiv.Perm (Fin (univ \ ({i, j} : Finset (Fin n))).card),
      Equiv.Perm.sign σ • ∏ a, (A.submatrix ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)) (σ a) a =
      ∏ a, A ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl (σ a))
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc a) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, CharTwo.neg_eq]
  rw [sum_congr rfl (fun σ _ => hs σ)]
  rw [perm_sum_bij _ _ rfl hc i j k l (by intro h; simp; tauto) (by intro h; simp; tauto) hij hkl A]
  rw [sum_filter]

theorem phi_expand {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ i, ∑ j, ∑ k, ∑ l,
      if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0 := by
  classical
  rw [phi_eq_sum]
  have h1 : ∀ π : Equiv.Perm (Fin n), (if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0) =
      ∑ i, ∑ j, if i < j ∧ π j < π i then ∏ h, A h (π h) else 0 := by
    intro π
    rw [← boole_mul, odd_indicator, sum_mul]
    apply sum_congr rfl; intro i _; rw [sum_mul]; apply sum_congr rfl; intro j _
    rw [boole_mul]
  rw [sum_congr rfl (fun π _ => h1 π), sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    have hP : ∀ π : Equiv.Perm (Fin n), ∏ h, A h (π h) =
        A i (π i) * A j (π j) * ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) := by
      intro π
      rw [← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩)]
      have : (univ.erase i).erase j = univ \ ({i, j} : Finset (Fin n)) := by
        ext x; simp; tauto
      rw [this]; ring
    have hR : ∀ k l : Fin n, (if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0)
        = ∑ π : Equiv.Perm (Fin n), if l < k ∧ π i = k ∧ π j = l then
            A i k * A j l * ∏ h ∈ univ \ ({i, j} : Finset (Fin n)), A h (π h) else 0 := by
      intro k l
      by_cases hlk : l < k
      · rw [if_pos ⟨hij, hlk⟩, complementaryMinor_eq A i j k l hne (ne_of_gt hlk), mul_sum]
        apply sum_congr rfl; intro π _
        by_cases hc : π i = k ∧ π j = l
        · rw [if_pos hc, if_pos ⟨hlk, hc⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
      · rw [if_neg (fun h => hlk h.2)]
        symm; apply sum_eq_zero; intro π _; rw [if_neg (fun h => hlk h.1)]
    simp_rw [hR]
    rw [sum_congr rfl (fun k _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl; intro π _
    rw [sum_eq_single (π i)]
    · rw [sum_eq_single (π j)]
      · by_cases hlt : π j < π i
        · rw [if_pos ⟨hij, hlt⟩, if_pos ⟨hlt, rfl, rfl⟩, hP]
        · rw [if_neg (fun h => hlt h.2), if_neg (fun h => hlt h.1)]
      · intro l _ hl; rw [if_neg (fun h => hl h.2.2.symm)]
      · simp
    · intro k _ hk; apply sum_eq_zero; intro l _; rw [if_neg (fun h => hk h.2.1.symm)]
    · simp
  · rw [sum_eq_zero (fun π _ => if_neg (fun h => hij h.1))]
    symm; apply sum_eq_zero; intro k _; apply sum_eq_zero; intro l _; rw [if_neg (fun h => hij h.1)]

theorem complementaryMinor_eq_zero_of_rank {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 3 ≤ n) (i j k l : Fin n) (hij : i ≠ j) :
    complementaryMinor A i j k l = 0 := by
  classical
  unfold complementaryMinor
  simp only
  split_ifs with hc
  · unfold orderedMinor
    by_contra hd
    have hu : IsUnit (A.submatrix ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 := Matrix.rank_submatrix_le A ((univ \ ({i, j} : Finset (Fin n))).orderEmbOfFin rfl)
        ((univ \ ({k, l} : Finset (Fin n))).orderEmbOfFin hc)
    rw [h1, Fintype.card_fin, card_compl_pair _ _ hij] at h2
    omega
  · rfl

end OPS.MA

namespace OPS
open OddPermSum.Evaluation

theorem phi_eq_zero_of_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1)
    (A : Matrix (Fin n) (Fin n) R) : phi A = 0 := by
  unfold phi; rw [MA.oddPolynomial_le_one hn]; simp

theorem gradient_eq_zero_of_le_one {R : Type*} [CommRing R] {n : ℕ} (hn : n ≤ 1)
    (A : Matrix (Fin n) (Fin n) R) : gradient A = 0 := by
  unfold OddPermSum.Evaluation.gradient; rw [MA.oddPolynomial_le_one hn]; funext j i; simp

theorem gradient_eq_phi_updateRow {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient A j i = phi (A.updateRow i (Pi.single j 1)) := by
  classical
  rw [MA.gradient_eq_sum, MA.phi_eq_sum]
  apply sum_congr rfl; intro π _
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ h ∈ univ.erase i, (A.updateRow i (Pi.single j 1)) h (π h) = ∏ h ∈ univ.erase i, A h (π h) := by
    apply prod_congr rfl; intro h hh
    rw [Matrix.updateRow_ne (ne_of_mem_erase hh)]
  rw [this, Matrix.updateRow_self]
  by_cases hs : Equiv.Perm.sign π = -1 <;> by_cases hj : π i = j
  · simp [hs, hj]
  · simp [hs, hj, Pi.single_apply]
  · simp [hs]
  · simp [hs]

theorem phi_eq_zero_of_rank {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 3 ≤ n) : phi A = 0 := by
  rw [MA.phi_expand]
  apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
  apply sum_eq_zero; intro k _; apply sum_eq_zero; intro l _
  split_ifs with hc
  · rw [MA.complementaryMinor_eq_zero_of_rank A h i j k l (ne_of_lt hc.1), mul_zero]
  · rfl

theorem gradient_eq_zero_of_rank {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (h : A.rank + 4 ≤ n) : gradient A = 0 := by
  funext j i
  rw [gradient_eq_phi_updateRow]
  have := MA.rank_updateRow_le A i (Pi.single j 1)
  exact phi_eq_zero_of_rank _ (by omega)

theorem minor_expansion_and_vanishing :
    (∀ (R : Type*) [CommRing R] [CharP R 2] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) R),
      phi A = ∑ i, ∑ j, ∑ k, ∑ l,
        if i < j ∧ l < k then A i k * A j l * complementaryMinor A i j k l else 0) ∧
    (∀ (F : Type*) [Field F] [CharP F 2] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) F), Matrix.rank A + 3 ≤ n → phi A = 0) :=
  ⟨fun _ _ _ _ A => MA.phi_expand A, fun _ _ _ _ A h => phi_eq_zero_of_rank A h⟩

end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS.MB
open OddPermSum.Evaluation Equiv

variable {R : Type*} [CommRing R]

theorem phi_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Perm (Fin n), if Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  unfold phi oddPolynomial
  rw [map_sum]
  refine sum_congr rfl fun π _ => ?_
  split_ifs <;> simp

theorem ind_mul [CharP R 2] (a b : ℤˣ) :
    (if a * b = -1 then (1:R) else 0) = (if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero]

theorem ind_prod [CharP R 2] {ι : Type*} (s : Finset ι) (g : ι → ℤˣ) :
    (if ∏ x ∈ s, g x = -1 then (1:R) else 0) = ∑ x ∈ s, (if g x = -1 then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ind_mul, ih]

theorem odd_ind [CharP R 2] {n : ℕ} (π : Perm (Fin n)) :
    (if Perm.sign π = -1 then (1:R) else 0) = ∑ i, ∑ j, if i < j ∧ π j < π i then 1 else 0 := by
  rw [Perm.sign_eq_prod_prod_Ioi, ind_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [ind_prod]
  rw [show (∑ j, if i < j ∧ π j < π i then (1:R) else 0) = ∑ j ∈ Ioi i, if π j < π i then 1 else 0
    from by rw [← sum_filter, ← sum_filter]; congr 1; ext j; simp]
  refine sum_congr rfl fun j hj => ?_
  have hij : i < j := by simpa using hj
  have hne : π i ≠ π j := fun h => (ne_of_lt hij) (π.injective h)
  by_cases h : π i < π j
  · have : ¬ π j < π i := not_lt.2 h.le
    simp [h, this]
  · have : π j < π i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
    simp [h, this]

theorem det_char2 [CharP R 2] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ π : Perm (Fin n), ∏ h, M h (π h) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine sum_congr rfl fun π _ => ?_
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> rw [h]
  · simp [Matrix.transpose_apply]
  · rw [Units.neg_smul, one_smul, CharTwo.neg_eq]; simp [Matrix.transpose_apply]

def rep {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) : Matrix (Fin n) (Fin n) R :=
  (M.updateRow i (Pi.single k 1)).updateRow j (Pi.single l 1)

theorem rep_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) (hij : i ≠ j)
    (π : Perm (Fin n)) :
    (if π i = k ∧ π j = l then ∏ h, M h (π h) else 0) = M i k * M j l * ∏ h, rep M i j k l h (π h) := by
  by_cases hc : π i = k ∧ π j = l
  · rw [if_pos hc]
    obtain ⟨hk, hl⟩ := hc
    have hfac : ∀ h, M h (π h) = rep M i j k l h (π h) *
        ((if h = i then M i k else 1) * (if h = j then M j l else 1)) := by
      intro h
      by_cases h1 : h = i
      · subst h1; simp [rep, Matrix.updateRow_apply, hij, hk]
      · by_cases h2 : h = j
        · subst h2; simp [rep, Matrix.updateRow_apply, h1, hl]
        · simp [rep, Matrix.updateRow_apply, h1, h2]
    rw [prod_congr rfl fun h _ => hfac h, prod_mul_distrib, prod_mul_distrib]
    simp [Finset.prod_ite_eq']
    ring
  · rw [if_neg hc]
    have : ∏ h, rep M i j k l h (π h) = 0 := by
      by_cases hk : π i = k
      · have hl : π j ≠ l := fun hl => hc ⟨hk, hl⟩
        exact prod_eq_zero (mem_univ j) (by simp [rep, Matrix.updateRow_apply, hl])
      · exact prod_eq_zero (mem_univ i) (by
          simp [rep, Matrix.updateRow_apply, hk, hij])
    rw [this, mul_zero]

theorem restricted_sum [CharP R 2] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j k l : Fin n)
    (hij : i ≠ j) :
    ∑ π : Perm (Fin n), (if π i = k ∧ π j = l then ∏ h, M h (π h) else 0) =
      M i k * M j l * (rep M i j k l).det := by
  rw [det_char2, mul_sum]
  exact sum_congr rfl fun π _ => rep_prod M i j k l hij π

theorem pick2 {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) (P : R) :
    (∑ k, ∑ l, if i < j ∧ l < k then (if π i = k ∧ π j = l then P else 0) else 0) =
      if i < j ∧ π j < π i then P else 0 := by
  rw [Finset.sum_eq_single (π i), Finset.sum_eq_single (π j)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    simp [Ne.symm hk]
  · simp

theorem phi_expand [CharP R 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ l < k then
      ∑ π : Perm (Fin n), (if π i = k ∧ π j = l then ∏ h, A h (π h) else 0) else 0 := by
  rw [phi_eq_sum]
  have pw : ∀ π : Perm (Fin n), (if Perm.sign π = -1 then ∏ h, A h (π h) else 0) =
      ∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l < k then
        (if π i = k ∧ π j = l then ∏ h, A h (π h) else 0) else 0) := by
    intro π
    have : (if Perm.sign π = -1 then ∏ h, A h (π h) else 0) =
        (if Perm.sign π = -1 then (1:R) else 0) * ∏ h, A h (π h) := by split_ifs <;> simp
    rw [this, odd_ind, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pick2]; split_ifs <;> simp
  simp_rw [pw]
  rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) (i j k l : Fin n)
    (hij : i ≠ j) :
    (rep A i j k l).det = A.det * (A⁻¹ k i * A⁻¹ l j - A⁻¹ k j * A⁻¹ l i) := by
  set B := A⁻¹ with hB
  let U : Matrix (Fin n) (Fin 2) R := Matrix.of fun y c =>
    if c = 0 then (if y = i then 1 else 0) else (if y = j then 1 else 0)
  let V : Matrix (Fin 2) (Fin n) R := Matrix.of fun c x =>
    if c = 0 then (Pi.single k (1:R) : Fin n → R) x - A i x else (Pi.single l (1:R) : Fin n → R) x - A j x
  have hrep : rep A i j k l = A + U * V := by
    ext y x
    simp only [rep, Matrix.updateRow_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      U, V, Matrix.of_apply]
    by_cases h2 : y = j
    · subst h2; simp [Ne.symm hij]
    · by_cases h1 : y = i
      · subst h1; simp [h2]
      · simp [h1, h2]
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA
  have key : ∀ (r : Fin n) (e : Fin n) (m : Fin n),
      ∑ x, ((Pi.single e (1:R) : Fin n → R) x - A r x) * B x m = B e m - (if r = m then 1 else 0) := by
    intro r e m
    have h1 : ∑ x, A r x * B x m = (A * B) r m := by simp [Matrix.mul_apply]
    rw [hAB, Matrix.one_apply] at h1
    simp only [sub_mul, sum_sub_distrib, h1]
    simp [Pi.single_apply]
  have hVB : ∀ c m, (V * B) c m = if c = 0 then B k m - (if i = m then 1 else 0)
      else B l m - (if j = m then 1 else 0) := by
    intro c m
    rw [Matrix.mul_apply]
    by_cases hc : c = 0
    · simp only [hc, V, Matrix.of_apply, if_true]; exact key i k m
    · simp only [hc, V, Matrix.of_apply, if_false]; exact key j l m
  have h0 : ∀ c, (V * B * U) c 0 = (V * B) c i := by
    intro c; rw [Matrix.mul_apply]; simp [U]
  have h1 : ∀ c, (V * B * U) c 1 = (V * B) c j := by
    intro c; rw [Matrix.mul_apply]; simp [U]
  rw [hrep, Matrix.det_add_mul U V hA, ← hB, Matrix.det_fin_two]
  simp only [Matrix.add_apply, h0, h1, hVB, Matrix.one_apply]
  simp [hij, Ne.symm hij]

theorem phi_eq_det_mul' [CharP R 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    phi A = A.det * (uncrossedSum A A⁻¹ + crossedSum A A⁻¹) := by
  rw [phi_expand, uncrossedSum, crossedSum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : i < j ∧ l < k
  · rw [if_pos h, if_pos h, if_pos h, restricted_sum A i j k l (ne_of_lt h.1), jacobi A hA i j k l
      (ne_of_lt h.1), CharTwo.sub_eq_add]
    ring
  · simp [h]

theorem pair_sum {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (w : Perm (Fin n) → R)
    (hw : ∀ π, w (π * swap p q) = w π) :
    ∑ π : Perm (Fin n), (if Perm.sign π = -1 then w π else 0) =
      ∑ π : Perm (Fin n), (if π p < π q then w π else 0) := by
  have split : ∀ π : Perm (Fin n), (if Perm.sign π = -1 then w π else 0) =
      (if Perm.sign π = -1 ∧ π p < π q then w π else 0) +
        (if Perm.sign π = -1 ∧ π q < π p then w π else 0) := by
    intro π
    have hne : π p ≠ π q := fun h => hpq (π.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  rw [sum_congr rfl fun π _ => split π, sum_add_distrib]
  have h2 : ∑ π : Perm (Fin n), (if Perm.sign π = -1 ∧ π q < π p then w π else 0) =
      ∑ π : Perm (Fin n), (if Perm.sign π = 1 ∧ π p < π q then w π else 0) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap p q))]
    refine sum_congr rfl fun π _ => ?_
    simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_swap hpq, Perm.mul_apply,
      swap_apply_left, swap_apply_right, hw]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  rw [h2, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]

theorem prod_eq_of_two {n : ℕ} (f g : Fin n → R) (p q : Fin n) (hpq : p ≠ q)
    (hrest : ∀ h, h ≠ p → h ≠ q → f h = g h) (hpq' : f p * f q = g p * g q) :
    ∏ h, f h = ∏ h, g h := by
  have hq : q ∈ (univ : Finset (Fin n)).erase p := by simp [Ne.symm hpq]
  rw [← mul_prod_erase _ f (mem_univ p), ← mul_prod_erase _ f hq,
    ← mul_prod_erase _ g (mem_univ p), ← mul_prod_erase _ g hq, ← mul_assoc, ← mul_assoc, hpq']
  congr 1
  refine prod_congr rfl fun h hh => ?_
  simp only [mem_erase] at hh
  exact hrest h hh.2.1 hh.1

theorem sum_lt_pairs {n : ℕ} (f : Fin n → Fin n → R) :
    ∑ j, ∑ k, (if j < k then f j k + f k j else 0) = ∑ j, ∑ k, f j k - ∑ j, f j j := by
  have e1 : ∑ j, ∑ k, (if j < k then f j k + f k j else 0) =
      ∑ j, ∑ k, (if j < k then f j k else 0) + ∑ j, ∑ k, (if k < j then f j k else 0) := by
    have : ∑ j, ∑ k, (if j < k then f k j else 0) = ∑ j, ∑ k, (if k < j then f j k else 0) :=
      Finset.sum_comm
    rw [← this, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e2 : ∑ j, ∑ k, f j k = ∑ j, ∑ k, (if j < k then f j k else 0) +
      ∑ j, ∑ k, (if k < j then f j k else 0) + ∑ j, f j j := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, show f j j = ∑ k, (if j = k then f j k else 0) by simp,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt.2 h.le, ne_of_lt h]
    · subst h; simp
    · simp [h, not_lt.2 h.le, Ne.symm (ne_of_lt h)]
  rw [e1, e2]; ring

theorem equal_row_identity' [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det)
    (p q : Fin n) (hpq : p ≠ q) (t : R) :
    phi (fun i j => if i = q then t * A p j else A i j) =
      t * A.det * ∑ j, (A p j)^2 * A⁻¹ j p * A⁻¹ j q := by
  set N : Matrix (Fin n) (Fin n) R := fun i j => if i = q then t * A p j else A i j with hN
  set B := A⁻¹ with hB
  rw [phi_eq_sum]
  rw [pair_sum p q hpq (fun π => ∏ h, N h (π h))]
  swap
  · intro π
    refine prod_eq_of_two _ _ p q hpq (fun h h1 h2 => ?_) ?_
    · simp [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    · simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hN, if_neg hpq, if_true]
      ring

  have hcol : ∀ π : Perm (Fin n), (if π p < π q then ∏ h, N h (π h) else 0) =
      ∑ j, ∑ k, (if j < k then (if π p = j ∧ π q = k then ∏ h, N h (π h) else 0) else 0) := by
    intro π
    rw [Finset.sum_eq_single (π p), Finset.sum_eq_single (π q)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
    · intro j _ hj; refine sum_eq_zero fun k _ => ?_; simp [Ne.symm hj]
    · simp
  rw [sum_congr rfl fun π _ => hcol π, Finset.sum_comm]
  have hrep : ∀ j k, rep N p q j k = rep A p q j k := by
    intro j k; ext x y
    simp only [rep, Matrix.updateRow_apply]
    by_cases h1 : x = q
    · simp [h1]
    · by_cases h2 : x = p
      · simp [h2]
      · simp [h1, h2, hN]
  have step : ∀ j k, ∑ π : Perm (Fin n), (if j < k then (if π p = j ∧ π q = k then
      ∏ h, N h (π h) else 0) else 0) =
      t * A.det * (if j < k then A p j * A p k * B j p * B k q + A p k * A p j * B k p * B j q
        else 0) := by
    intro j k
    by_cases hjk : j < k
    · simp only [if_pos hjk]
      rw [restricted_sum N p q j k hpq, hrep, jacobi A hA p q j k hpq, ← hB, CharTwo.sub_eq_add]
      simp only [hN, if_neg hpq, if_true]
      ring
    · simp [hjk]
  simp_rw [Finset.sum_comm (γ := Perm (Fin n)), step, ← mul_sum]
  rw [sum_lt_pairs (fun j k => A p j * A p k * B j p * B k q)]
  have hAB : ∑ k, A p k * B k q = 0 := by
    have : (A * B) p q = 0 := by rw [Matrix.mul_nonsing_inv A hA]; simp [hpq]
    simpa [Matrix.mul_apply] using this
  have hsplit : ∑ j, ∑ k, A p j * A p k * B j p * B k q =
      (∑ j, A p j * B j p) * ∑ k, A p k * B k q := by
    rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  rw [hsplit, hAB, mul_zero, zero_sub, CharTwo.neg_eq]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

theorem pderiv_prod_zero {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) (s : Finset (Fin n))
    (hs : i ∉ s) :
    MvPolynomial.pderiv (i, j) (∏ h ∈ s, (MvPolynomial.X (h, π h) : MvPolynomial (Fin n × Fin n) R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih (fun h => hs (mem_insert_of_mem h)),
      MvPolynomial.pderiv_X]
    have hai : a ≠ i := fun h => hs (h ▸ mem_insert_self a s)
    simp [Pi.single_apply, hai]

theorem pderiv_prod {n : ℕ} (π : Perm (Fin n)) (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (∏ h, (MvPolynomial.X (h, π h) : MvPolynomial (Fin n × Fin n) R)) =
      if π i = j then ∏ h ∈ univ.erase i, MvPolynomial.X (h, π h) else 0 := by
  rw [← mul_prod_erase univ _ (mem_univ i), Derivation.leibniz,
    pderiv_prod_zero π i j _ (notMem_erase i univ), MvPolynomial.pderiv_X]
  by_cases h : π i = j
  · simp [h]
  · simp [Pi.single_apply, h]

theorem gradient_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gradient A j i = ∑ π : Perm (Fin n), (if Perm.sign π = -1 then
      (if π i = j then ∏ h ∈ univ.erase i, A h (π h) else 0) else 0) := by
  unfold OddPermSum.Evaluation.gradient oddPolynomial
  rw [map_sum, map_sum]
  refine sum_congr rfl fun π _ => ?_
  split_ifs with h1 h2 h2
  · rw [pderiv_prod, if_pos h2]; simp
  · rw [pderiv_prod, if_neg h2]; simp
  all_goals simp

theorem mul_gradient {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (p q : Fin n) :
    (A * gradient A) p q = phi (A.updateRow q (A p)) := by
  rw [Matrix.mul_apply, phi_eq_sum]
  simp_rw [gradient_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ q)]
  split_ifs with h
  · rw [Finset.sum_eq_single (π q)]
    · simp only [if_true, Matrix.updateRow_self]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      rw [Matrix.updateRow_ne (ne_of_mem_erase hx)]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp

theorem invertible_gradient_formula' [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    gradient A = A.det • (A⁻¹ * gradientCoefficient A A⁻¹ * A⁻¹) +
      (phi A + A.det) • A⁻¹ := by
  set B := A⁻¹ with hB
  set C := gradientCoefficient A B with hC
  have hH : A * gradient A = A.det • (C * B) + (phi A + A.det) • (1 : Matrix (Fin n) (Fin n) R) := by
    ext p q
    rw [mul_gradient]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.updateRow_eq_self, if_pos rfl]
      have h1 : (C * B) p p = 1 := by
        have hAB : ∑ j, A p j * B j p = 1 := by
          have : (A * B) p p = 1 := by rw [Matrix.mul_nonsing_inv A hA]; simp
          simpa [Matrix.mul_apply] using this
        have : (C * B) p p = (∑ j, A p j * B j p) ^ 2 := by
          rw [sum_pow_char, Matrix.mul_apply]
          refine sum_congr rfl fun j _ => ?_
          simp only [hC, gradientCoefficient]; ring
        rw [this, hAB, one_pow]
      rw [h1, mul_one, mul_one, ← add_assoc, add_comm (A.det) (phi A), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · have hrow : A.updateRow q (A p) = fun i j => if i = q then 1 * A p j else A i j := by
        ext i j; by_cases h : i = q
        · subst h; simp
        · simp [Matrix.updateRow_ne h, h]
      rw [hrow, equal_row_identity' n A hA p q hpq 1, if_neg hpq, mul_zero, add_zero, one_mul,
        Matrix.mul_apply]
      congr 1
  have : gradient A = B * (A * gradient A) := (Matrix.nonsing_inv_mul_cancel_left (A := A) (gradient A) hA).symm
  rw [this, hH, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]

end OPS.MB

namespace OPS
open OddPermSum.Evaluation

theorem phi_eq_det_mul {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    phi A = A.det * (uncrossedSum A A⁻¹ + crossedSum A A⁻¹) :=
  OPS.MB.phi_eq_det_mul' A hA

theorem equal_row_identity {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det)
    (p q : Fin n) (hpq : p ≠ q) (t : R) :
    phi (fun i j => if i = q then t * A p j else A i j) =
      t * A.det * ∑ j, (A p j)^2 * A⁻¹ j p * A⁻¹ j q :=
  OPS.MB.equal_row_identity' n A hA p q hpq t

theorem invertible_gradient_formula {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    gradient A = A.det • (A⁻¹ * gradientCoefficient A A⁻¹ * A⁻¹) +
      (phi A + A.det) • A⁻¹ :=
  OPS.MB.invertible_gradient_formula' n A hA

end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS.MC
open OddPermSum.Evaluation

theorem phi_eq_sum {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    phi A = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then ∏ i, A i (π i) else 0 := by
  simp [phi, oddPolynomial, map_sum, apply_ite, map_prod]

def eqv (n k : ℕ) : Fin n ≃ {x : Fin (n+k) // x.val < n} where
  toFun i := ⟨Fin.castAdd k i, i.isLt⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv i := by ext; simp
  right_inv x := by ext; simp

def ext (n k : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+k)) :=
  Equiv.Perm.ofSubtype ((eqv n k).permCongr σ)

theorem ext_castAdd (n k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ext n k σ (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  unfold ext
  rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : Fin (n+k) => x.val < n) _ (show (Fin.castAdd k i).val < n from i.isLt)]
  simp [Equiv.permCongr_apply, eqv]

theorem ext_natAdd (n k : ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin k) :
    ext n k σ (Fin.natAdd n a) = Fin.natAdd n a := by
  unfold ext
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun x : Fin (n+k) => x.val < n)]
  simp

theorem sign_ext (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (ext n k σ) = Equiv.Perm.sign σ := by
  unfold ext
  rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

theorem ext_injective (n k : ℕ) : Function.Injective (ext n k) := by
  intro σ τ h
  ext i
  have := congrArg (fun π => π (Fin.castAdd k i)) h
  simp only [ext_castAdd] at this
  exact congrArg Fin.val (Fin.castAdd_injective _ _ this)

theorem mem_range_ext (n k : ℕ) (π : Equiv.Perm (Fin (n+k)))
    (hπ : ∀ a : Fin k, π (Fin.natAdd n a) = Fin.natAdd n a) : ∃ σ, ext n k σ = π := by
  have hfix : ∀ x : Fin (n+k), ¬ x.val < n → π x = x := by
    intro x hx
    have := hπ ⟨x.val - n, by omega⟩
    have hx' : Fin.natAdd n ⟨x.val - n, by omega⟩ = x := by ext; simp; omega
    rwa [hx'] at this
  have h₁ : ∀ x, (π x).val < n ↔ x.val < n := by
    intro x
    constructor
    · intro h
      by_contra hx
      have := hfix x hx
      rw [this] at h; exact hx h
    · intro h
      by_contra hx
      have h2 := hfix (π x) hx
      have := π.injective h2
      rw [this] at hx; exact hx h
  refine ⟨(eqv n k).symm.permCongr (π.subtypePerm h₁), ?_⟩
  unfold ext
  rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  exact Equiv.Perm.ofSubtype_subtypePerm h₁ (fun x hx => by
    by_contra h; exact hx (hfix x h))

theorem border_low {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (y : Fin (n+k)) :
    border cr cc X t (Fin.castAdd k i) y = border cr cc X 0 (Fin.castAdd k i) y := by
  simp [border]

theorem border_high {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a : Fin k) (y : Fin (n+k)) :
    border cr cc X t (Fin.natAdd n a) y =
      if y = Fin.natAdd n a then t a else border cr cc X 0 (Fin.natAdd n a) y := by
  by_cases hy : y = Fin.natAdd n a
  · subst hy; simp [border]
  · rw [if_neg hy]
    unfold border
    simp only [Fin.val_natAdd, show ¬ (n + a.val < n) by omega, dite_false]
    by_cases hyn : y.val < n
    · simp [hyn]
    · simp only [hyn, dite_false, Pi.zero_apply]
      have : ¬ (n + a.val - n = y.val - n) := by
        intro h; apply hy; ext; simp; omega
      simp only [this, if_false]

theorem border_low' {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (ε : Fin k → Bool) (i : Fin n) (y : Fin (n+k)) :
    border cr cc X (fun a => if ε a then 1 else 0) (Fin.castAdd k i) y =
      border cr cc X 0 (Fin.castAdd k i) y := border_low cr cc X _ i y

theorem border_high' {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (ε : Fin k → Bool) (a : Fin k) (y : Fin (n+k)) :
    border cr cc X (fun a => if ε a then 1 else 0) (Fin.natAdd n a) y =
      if y = Fin.natAdd n a then (if ε a then 1 else 0) else border cr cc X 0 (Fin.natAdd n a) y :=
  border_high cr cc X _ a y

theorem bool_sum_prod {R : Type*} [CommRing R] [CharP R 2] {k : ℕ} (P : Fin k → Prop)
    [DecidablePred P] (d : Fin k → R) :
    ∑ ε : Fin k → Bool, ∏ a, (if P a then (if ε a then (1:R) else 0) else d a) =
      if ∀ a, P a then 1 else 0 := by
  rw [← Fintype.prod_sum (fun a (b : Bool) => if P a then (if b then (1:R) else 0) else d a)]
  have : ∀ a, (∑ b : Bool, if P a then (if b then (1:R) else 0) else d a) = if P a then 1 else 0 := by
    intro a
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    split_ifs
    · simp
    · exact CharTwo.add_self_eq_zero _
  simp only [this]
  rw [Finset.prod_boole]
  simp

theorem border_phi_sum {R : Type*} [CommRing R] [CharP R 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) R) :
    phi X = ∑ ε : Fin k → Bool, phi (border cr cc X (fun a => if ε a then 1 else 0)) := by
  classical
  simp only [phi_eq_sum]
  rw [Finset.sum_comm]

  have key : ∀ π : Equiv.Perm (Fin (n+k)),
      (∑ ε : Fin k → Bool, if Equiv.Perm.sign π = -1 then
        ∏ i, border cr cc X (fun a => if ε a then 1 else 0) i (π i) else 0) =
      if Equiv.Perm.sign π = -1 then
        (∏ i : Fin n, border cr cc X 0 (Fin.castAdd k i) (π (Fin.castAdd k i))) *
          (if ∀ a, π (Fin.natAdd n a) = Fin.natAdd n a then 1 else 0) else 0 := by
    intro π
    by_cases hs : Equiv.Perm.sign π = -1
    · simp only [hs, if_true, Fin.prod_univ_add, border_low', border_high']
      rw [← Finset.mul_sum]
      congr 1
      exact bool_sum_prod _ _
    · simp [hs]
  simp only [key]
  apply Fintype.sum_of_injective (ext n k) (ext_injective n k)
  · intro π hπ
    have : ¬ ∀ a, π (Fin.natAdd n a) = Fin.natAdd n a := by
      intro h; obtain ⟨σ, hσ⟩ := mem_range_ext n k π h; exact hπ ⟨σ, hσ⟩
    simp [this]
  · intro σ
    rw [sign_ext]
    have hfix : ∀ a, ext n k σ (Fin.natAdd n a) = Fin.natAdd n a := ext_natAdd n k σ
    simp only [hfix, implies_true, if_true, mul_one, ext_castAdd]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [border]

theorem pderiv_prod_X {F : Type*} [Field F] {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (∏ l : Fin n, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) =
      if π i = j then ∏ l ∈ univ.erase i, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)
      else 0 := by
  classical
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Derivation.leibniz]
  have h0 : MvPolynomial.pderiv (i, j)
      (∏ l ∈ univ.erase i, (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hm
    have := MvPolynomial.vars_prod (s := univ.erase i)
      (fun l => (MvPolynomial.X (l, π l) : MvPolynomial (Fin n × Fin n) F)) hm
    simp only [Finset.mem_biUnion, MvPolynomial.vars_X, Finset.mem_singleton] at this
    obtain ⟨l, hl, hl2⟩ := this
    simp only [Prod.mk.injEq] at hl2
    exact (Finset.mem_erase.1 hl).1 hl2.1.symm
  rw [h0, MvPolynomial.pderiv_X]
  by_cases h : π i = j
  · simp [h]
  · have : (i, j) ≠ (i, π i) := by intro e; simp only [Prod.mk.injEq] at e; exact h e.2.symm
    simp [Pi.single_apply, h, Ne.symm h]

theorem gradient_eq_sum {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient A j i = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then
      (if π i = j then ∏ l ∈ univ.erase i, A l (π l) else 0) else 0 := by
  classical
  simp only [OddPermSum.Evaluation.gradient, oddPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with h1 h2
  · rw [pderiv_prod_X, if_pos h2]; simp [map_prod]
  · rw [pderiv_prod_X, if_neg h2]; simp
  · simp

theorem phi_updateRow {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (w : Fin n → R) :
    phi (M.updateRow r w) = ∑ π : Equiv.Perm (Fin n), if Equiv.Perm.sign π = -1 then
      w (π r) * ∏ l ∈ univ.erase r, M l (π l) else 0 := by
  classical
  rw [phi_eq_sum]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs
  · have : (fun l => M.updateRow r w l (π l)) = Function.update (fun l => M l (π l)) r (w (π r)) := by
      funext l
      by_cases hl : l = r
      · subst hl; simp
      · simp [Matrix.updateRow_ne hl, hl]
    rw [show (∏ i, M.updateRow r w i (π i)) = ∏ i, (fun l => M.updateRow r w l (π l)) i from rfl, this,
      Finset.prod_update_of_mem (mem_univ r), Finset.sdiff_singleton_eq_erase]
  · rfl

theorem gradient_eq_phi_updateRow {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient A j i = phi (A.updateRow i (Pi.single j 1)) := by
  classical
  rw [gradient_eq_sum, phi_updateRow]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs with h1 h2
  · simp [h2]
  · simp [Pi.single_apply, h2]
  · rfl

theorem phi_updateRow_add {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (r : Fin n)
    (u v : Fin n → R) :
    phi (M.updateRow r (u + v)) = phi (M.updateRow r u) + phi (M.updateRow r v) := by
  simp only [phi_updateRow, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  split_ifs <;> simp [add_mul]

theorem phi_updateRow_zero {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (r : Fin n) : phi (M.updateRow r 0) = 0 := by
  simp [phi_updateRow]

def brow {R : Type*} [CommRing R] {n k : ℕ} (cr : Fin k → Fin n) (i : Fin n) (w : Fin n → R) :
    Fin (n+k) → R :=
  fun c => if h : c.val < n then w ⟨c.val, h⟩ else
    if i = cr ⟨c.val - n, by omega⟩ then 1 else 0

theorem border_updateRow {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (w : Fin n → R) :
    border cr cc (X.updateRow i w) t = (border cr cc X t).updateRow (Fin.castAdd k i) (brow cr i w) := by
  funext a b
  by_cases ha : a = Fin.castAdd k i
  · subst ha
    simp only [Matrix.updateRow_self]
    unfold border brow
    simp
  · rw [Matrix.updateRow_ne ha]
    unfold border
    by_cases han : a.val < n
    · have : (⟨a.val, han⟩ : Fin n) ≠ i := by
        intro e; apply ha; ext; simp [← e]
      simp [han, Matrix.updateRow_ne this]
    · simp [han]

theorem brow_single {R : Type*} [CommRing R] {n k : ℕ} (cr : Fin k → Fin n) (i j : Fin n) :
    brow cr i (Pi.single j (1:R)) = Pi.single (Fin.castAdd k j) 1 + brow cr i 0 := by
  funext c
  unfold brow
  by_cases hc : c.val < n
  · simp only [hc, dite_true, Pi.add_apply, Pi.zero_apply, add_zero]
    by_cases hj : c = Fin.castAdd k j
    · subst hj; simp
    · have : (⟨c.val, hc⟩ : Fin n) ≠ j := by intro e; apply hj; ext; simp [← e]
      simp [Pi.single_apply, this, hj]
  · have : c ≠ Fin.castAdd k j := by intro e; apply hc; rw [e]; simp
    simp [hc, Pi.single_apply, this]

theorem border_gradient_sum {F : Type*} [Field F] [CharP F 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient X j i = ∑ ε : Fin k → Bool,
      gradient (border cr cc X (fun a => if ε a then 1 else 0)) (Fin.castAdd k j) (Fin.castAdd k i) := by
  rw [gradient_eq_phi_updateRow, border_phi_sum cr cc]
  simp only [gradient_eq_phi_updateRow, border_updateRow, brow_single, phi_updateRow_add,
    Finset.sum_add_distrib]
  have h0 : ∑ ε : Fin k → Bool, phi ((border cr cc X (fun a => if ε a then 1 else 0)).updateRow
      (Fin.castAdd k i) (brow cr i 0)) = 0 := by
    simp only [← border_updateRow]
    rw [← border_phi_sum]
    exact phi_updateRow_zero X i
  rw [h0, add_zero]

theorem sum_bool_fun_eq_sum_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : (Fin k → Bool) → M) :
    ∑ ε : Fin k → Bool, f ε = ∑ e ∈ range (2 ^ k), f (fun a => e.testBit a.val) := by
  rw [← Fin.sum_univ_eq_sum_range (fun e => f (fun a => e.testBit a.val))]
  symm
  apply Fintype.sum_bijective (fun e : Fin (2^k) => fun a : Fin k => e.val.testBit a.val)
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro e1 e2 h
    ext; apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < k
    · exact congrFun h ⟨b, hb⟩
    · have h2 : 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le e1.isLt h2),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le e2.isLt h2)]
  · intro e; rfl

theorem border_castAdd_castAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i j : Fin n) :
    border cr cc X t (Fin.castAdd k i) (Fin.castAdd k j) = X i j := by simp [border]

theorem border_castAdd_natAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (i : Fin n) (a : Fin k) :
    border cr cc X t (Fin.castAdd k i) (Fin.natAdd n a) = if i = cr a then 1 else 0 := by
  unfold border
  simp only [Fin.coe_castAdd, i.isLt, dite_true, Fin.val_natAdd,
    show ¬ (n + a.val < n) by omega, dite_false]
  congr 2; ext; simp

theorem border_natAdd_castAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a : Fin k) (j : Fin n) :
    border cr cc X t (Fin.natAdd n a) (Fin.castAdd k j) = if j = cc a then 1 else 0 := by
  unfold border
  simp only [Fin.coe_castAdd, j.isLt, dite_true, Fin.val_natAdd,
    show ¬ (n + a.val < n) by omega, dite_false]
  congr 2; ext; simp

theorem border_natAdd_natAdd {R : Type*} [CommRing R] {n k : ℕ} (cr cc : Fin k → Fin n)
    (X : Matrix (Fin n) (Fin n) R) (t : Fin k → R) (a b : Fin k) :
    border cr cc X t (Fin.natAdd n a) (Fin.natAdd n b) = if a = b then t a else 0 := by
  unfold border
  simp only [Fin.val_natAdd, show ¬ (n + a.val < n) by omega, show ¬ (n + b.val < n) by omega,
    dite_false, Nat.add_sub_cancel_left]
  by_cases h : a = b
  · subst h; simp
  · have : a.val ≠ b.val := fun e => h (Fin.ext e)
    simp [this, h]

open Matrix in
theorem border_isUnit {F : Type*} [Field F] {n r k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det)
    (hspan : ∃ Lc : Matrix (Fin n) (Fin r) F, A = Lc * A.submatrix p id)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a, p a ≠ i)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a, q a ≠ j)
    (t : Fin k → F) : IsUnit (border cr cc A t).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  set x : Fin n → F := fun j => v (Fin.castAdd k j) with hxdef
  set y : Fin k → F := fun a => v (Fin.natAdd n a) with hydef
  have hrow : ∀ i : Fin n, (A *ᵥ x) i + ∑ a, (if i = cr a then y a else 0) = 0 := by
    intro i
    have := congrFun hv (Fin.castAdd k i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, border_castAdd_castAdd,
      border_castAdd_natAdd, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct, x, y, ite_mul] using this
  have hcol : ∀ a : Fin k, x (cc a) + t a * y a = 0 := by
    intro a
    have := congrFun hv (Fin.natAdd n a)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, border_natAdd_castAdd,
      border_natAdd_natAdd, Pi.zero_apply, ite_mul, one_mul, zero_mul] at this
    simpa [x, y, Finset.sum_ite_eq] using this
  have hpiv : ∀ b, (A *ᵥ x) (p b) = 0 := by
    intro b
    have h1 := hrow (p b)
    have : ∀ a, ¬ (p b = cr a) := by
      intro a e
      have := (hcrr (p b)).1 ⟨a, e.symm⟩ b
      exact this rfl
    simpa [this] using h1
  obtain ⟨Lc, hLc⟩ := hspan
  have hAx : A *ᵥ x = 0 := by
    have hs : A.submatrix p id *ᵥ x = 0 := by
      funext b; exact hpiv b
    rw [hLc, ← Matrix.mulVec_mulVec]
    simp only [← hLc, hs, Matrix.mulVec_zero]
  have hy : ∀ a, y a = 0 := by
    intro a
    have h1 := hrow (cr a)
    rw [hAx, Pi.zero_apply, zero_add] at h1
    simpa [hcr.eq_iff, Finset.sum_ite_eq] using h1
  have hxc : ∀ a, x (cc a) = 0 := by
    intro a; have := hcol a; rwa [hy a, mul_zero, add_zero] at this
  have hxoff : ∀ j, (∀ c, q c ≠ j) → x j = 0 := by
    intro j hj
    obtain ⟨b, hb⟩ := (hccr j).2 hj
    rw [← hb]; exact hxc b
  have hq : Function.Injective q := by
    intro c1 c2 e
    by_contra hne
    apply hZ.ne_zero
    exact Matrix.det_zero_of_column_eq hne (fun b => by simp [e])
  have hZx : (A.submatrix p q) *ᵥ (fun c => x (q c)) = 0 := by
    funext b
    have h1 := hpiv b
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at h1 ⊢
    rw [← h1]
    apply Fintype.sum_of_injective q hq
    · intro j hj
      have : x j = 0 := hxoff j (fun c e => hj ⟨c, e⟩)
      simp [this]
    · intro c; rfl
  have hxq : (fun c => x (q c)) = 0 := by
    by_contra hne
    exact hZ.ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hZx⟩)
  have hx : ∀ j, x j = 0 := by
    intro j
    by_cases hj : ∃ c, q c = j
    · obtain ⟨c, rfl⟩ := hj; exact congrFun hxq c
    · exact hxoff j (fun c e => hj ⟨c, e⟩)
  funext c
  refine Fin.addCases (fun i => ?_) (fun a => ?_) c
  · exact hx i
  · exact hy a

open Matrix in
theorem span_of_rank {F : Type*} [Field F] {n r : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det) (hr : A.rank = r) :
    ∃ Lc : Matrix (Fin n) (Fin r) F, A = Lc * A.submatrix p id := by
  classical
  have hli : LinearIndependent F (fun a => A (p a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv : g ᵥ* (A.submatrix p q) = 0 := by
      funext c
      have := congrFun hg (q c)
      simpa [vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    exact hZ.ne_zero (Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, fun h => ha (by rw [h]; rfl), hv⟩)
  have hle : Submodule.span F (Set.range (fun a => A (p a))) ≤ Submodule.span F (Set.range A.row) := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨p a, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hli, ← rank_eq_finrank_span_row, hr, Fintype.card_fin])
  have hmem : ∀ i, ∃ c : Fin r → F, ∑ a, c a • A (p a) = A i := by
    intro i
    have : A i ∈ Submodule.span F (Set.range (fun a => A (p a))) := by
      rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun F).1 this
  choose c hc using hmem
  refine ⟨Matrix.of (fun i a => c i a), ?_⟩
  funext i j
  rw [Matrix.mul_apply]
  conv_lhs => rw [← hc i]
  simp [Finset.sum_apply]

theorem boolean_border_identity {F : Type*} [Field F] [CharP F 2]
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) F) (b : RankBorder A k) :
    (∀ t : Fin k → F, IsUnit (border b.rows b.cols A t).det) ∧
    (oddPolynomial F n =
      ∑ ε : Fin k → Bool,
        phi (border b.rows b.cols
          (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
          (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)))) := by
  classical
  constructor
  · intro t
    have hZ : IsUnit (A.submatrix (b.I.orderEmbOfFin b.rowCard) (b.J.orderEmbOfFin b.colCard)).det :=
      b.minorUnit
    refine border_isUnit A _ _ hZ (span_of_rank A _ _ hZ rfl) b.rows b.cols b.rows.injective ?_ ?_ t
    · intro i
      have h1 : (∃ b', b.rows b' = i) ↔ i ∉ b.I := by
        have := congrArg (fun s : Set (Fin n) => i ∈ s) b.rowRange
        simpa using this
      rw [h1]
      constructor
      · intro hi a e
        apply hi
        have : i ∈ Set.range (b.I.orderEmbOfFin b.rowCard) := ⟨a, e⟩
        rwa [Finset.range_orderEmbOfFin] at this
      · intro h hi
        have : i ∈ Set.range (b.I.orderEmbOfFin b.rowCard) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨a, ha⟩ := this
        exact h a ha
    · intro j
      have h1 : (∃ b', b.cols b' = j) ↔ j ∉ b.J := by
        have := congrArg (fun s : Set (Fin n) => j ∈ s) b.colRange
        simpa using this
      rw [h1]
      constructor
      · intro hj a e
        apply hj
        have : j ∈ Set.range (b.J.orderEmbOfFin b.colCard) := ⟨a, e⟩
        rwa [Finset.range_orderEmbOfFin] at this
      · intro h hj
        have : j ∈ Set.range (b.J.orderEmbOfFin b.colCard) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        obtain ⟨a, ha⟩ := this
        exact h a ha
  · have h1 := border_phi_sum (R := MvPolynomial (Fin n × Fin n) F) b.rows b.cols
      (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
    have h2 : phi (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F)) =
        oddPolynomial F n := by
      unfold phi; simp [oddPolynomial, map_sum, apply_ite, map_prod]
    have h3 : ∀ ε : Fin k → Bool, (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)) =
        (fun a => if ε a then (1 : MvPolynomial (Fin n × Fin n) F) else 0) := by
      intro ε; funext a; split_ifs <;> simp
    simp only [h3]
    rw [← h1, h2]

end OPS.MC

namespace OPS
open OddPermSum.Evaluation

theorem border_phi_sum {R : Type*} [CommRing R] [CharP R 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) R) :
    phi X = ∑ ε : Fin k → Bool, phi (border cr cc X (fun a => if ε a then 1 else 0)) :=
  OPS.MC.border_phi_sum cr cc X

theorem border_gradient_sum {F : Type*} [Field F] [CharP F 2] {n k : ℕ}
    (cr cc : Fin k → Fin n) (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    gradient X j i = ∑ ε : Fin k → Bool,
      gradient (border cr cc X (fun a => if ε a then 1 else 0)) (Fin.castAdd k j) (Fin.castAdd k i) :=
  OPS.MC.border_gradient_sum cr cc X i j

theorem sum_bool_fun_eq_sum_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : (Fin k → Bool) → M) :
    ∑ ε : Fin k → Bool, f ε = ∑ e ∈ range (2 ^ k), f (fun a => e.testBit a.val) :=
  OPS.MC.sum_bool_fun_eq_sum_range k f

theorem border_isUnit {F : Type*} [Field F] {n r k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det)
    (hspan : ∃ Lc : Matrix (Fin n) (Fin r) F, A = Lc * A.submatrix p id)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a, p a ≠ i)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a, q a ≠ j)
    (t : Fin k → F) : IsUnit (border cr cc A t).det :=
  OPS.MC.border_isUnit A p q hZ hspan cr cc hcr hcrr hccr t

theorem boolean_border_identity {F : Type*} [Field F] [CharP F 2]
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) F) (b : RankBorder A k) :
    (∀ t : Fin k → F, IsUnit (border b.rows b.cols A t).det) ∧
    (oddPolynomial F n =
      ∑ ε : Fin k → Bool,
        phi (border b.rows b.cols
          (fun i j => (MvPolynomial.X (i,j) : MvPolynomial (Fin n × Fin n) F))
          (fun a => MvPolynomial.C (if ε a then (1 : F) else 0)))) :=
  OPS.MC.boolean_border_identity n k A b

end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

namespace MD

theorem sum4_rev {R I J L K : Type*} [AddCommMonoid R] (si : Finset I) (sj : Finset J) (sl : Finset L) (sk : Finset K) (f : I → J → L → K → R) :
    ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, ∑ k ∈ sk, f i j l k = ∑ k ∈ sk, ∑ l ∈ sl, ∑ j ∈ sj, ∑ i ∈ si, f i j l k := by
  calc ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, ∑ k ∈ sk, f i j l k
      = ∑ i ∈ si, ∑ j ∈ sj, ∑ k ∈ sk, ∑ l ∈ sl, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ si, ∑ k ∈ sk, ∑ j ∈ sj, ∑ l ∈ sl, f i j l k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ i ∈ si, ∑ j ∈ sj, ∑ l ∈ sl, f i j l k := sum_comm
    _ = ∑ k ∈ sk, ∑ i ∈ si, ∑ l ∈ sl, ∑ j ∈ sj, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ l ∈ sl, ∑ i ∈ si, ∑ j ∈ sj, f i j l k := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ sk, ∑ l ∈ sl, ∑ j ∈ sj, ∑ i ∈ si, f i j l k :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem uncrossed_aux {R : Type*} [CommRing R] {n : ℕ}
    (A B X U L : Matrix (Fin n) (Fin n) R) (hX : X = fun i k => A i k * B k i)
    (hU : U = fun i j => if i < j then 1 else 0) (hL : L = fun l k => if l < k then 1 else 0) :
    uncrossedSum A B = ∑ j, ∑ l, X j l * (L * (X.transpose * U)) l j := by
  simp only [uncrossedSum, Matrix.mul_apply, Matrix.transpose_apply, mul_sum]
  subst hX hU hL
  conv_rhs => rw [sum4_rev]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_congr rfl fun k _ => sum_comm]
  rw [sum_comm (s := univ) (t := univ) (f := fun j k => ∑ l, _)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp_all <;> ring

theorem le_paddingSize (n : ℕ) : n ≤ paddingSize n := Nat.le_pow_clog (by norm_num) n

theorem nat2_apply {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    nat2 A i j = A i j := by simp [nat2]

theorem nat2_pad {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i k : ℕ) :
    nat2 (dyadicPadding A) i k =
      if n ≤ i ∧ i = k ∧ i < paddingSize n then 1 else nat2 A i k := by
  have hn := le_paddingSize n
  unfold nat2 dyadicPadding
  by_cases hi : i < paddingSize n <;> by_cases hk : k < paddingSize n <;>
    by_cases hin : i < n <;> by_cases hkn : k < n <;> simp [hi, hk, hin, hkn, Fin.ext_iff]
  all_goals first | (intros; exfalso; omega) | (simp [show n ≤ i by omega]) | (exfalso; omega)

theorem crossedSum_nat {R : Type*} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    crossedSum A B = ∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range m, ∑ l ∈ range m,
      if i < j ∧ l < k then nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i else 0 := by
  unfold crossedSum
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  simp only [nat2_apply, Fin.lt_def]

theorem sum_range_pad {M : Type*} [AddCommMonoid M] {n N : ℕ} (hn : n ≤ N) (f : ℕ → M)
    (hf : ∀ i, n ≤ i → i < N → f i = 0) : ∑ i ∈ range N, f i = ∑ i ∈ range n, f i := by
  symm
  apply sum_subset (range_subset_range.2 hn)
  intro i hi hni; simp at hi hni; exact hf i hni hi

theorem pad_z {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (a b : ℕ)
    (h : n ≤ a ∨ n ≤ b) (hab : a ≠ b) : nat2 (dyadicPadding A) a b = 0 := by
  rw [nat2_pad, if_neg (by omega)]; unfold nat2; rw [dif_neg]; omega

theorem pad_vanish {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (i j k l : ℕ) (h : n ≤ i ∨ n ≤ j ∨ n ≤ k ∨ n ≤ l) :
    (if i < j ∧ l < k then nat2 (dyadicPadding A) i k * nat2 (dyadicPadding B) k j *
      nat2 (dyadicPadding A) j l * nat2 (dyadicPadding B) l i else 0) = 0 := by
  split_ifs with hc
  · rcases h with h | h | h | h
    · by_cases e : i = k
      · subst e; rw [pad_z B i j (Or.inl h) (by omega)]; ring
      · rw [pad_z A i k (Or.inl h) e]; ring
    · by_cases e : k = j
      · subst e; rw [pad_z A k l (Or.inl h) (by omega)]; ring
      · rw [pad_z B k j (Or.inr h) e]; ring
    · by_cases e : i = k
      · subst e; rw [pad_z B i j (Or.inl h) (by omega)]; ring
      · rw [pad_z A i k (Or.inr h) e]; ring
    · by_cases e : j = l
      · subst e; rw [pad_z B j i (Or.inl h) (by omega)]; ring
      · rw [pad_z A j l (Or.inr h) e]; ring
  · rfl

theorem two_pow_split (h a : ℕ) (ha : a < h) : 2 * 2 ^ a * 2 ^ (h - a - 1) = 2 ^ h := by
  rw [show 2 * 2 ^ a * 2 ^ (h - a - 1) = 2 ^ (a + (h - a - 1) + 1) by ring]
  congr 1; omega

theorem pairs_partition {M : Type*} [AddCommMonoid M] (h : ℕ) (g : ℕ → ℕ → M) :
    ∑ i ∈ range (2^h), ∑ j ∈ range (2^h), (if i < j then g i j else 0) =
    ∑ a ∈ range h, ∑ x ∈ range (2^a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
      g (2*x*2^(h-a-1) + i) ((2*x+1)*2^(h-a-1) + j) := by
  induction h generalizing g with
  | zero => simp
  | succ h ih =>
    set N := 2 ^ h with hN
    rw [show 2 ^ (h+1) = N + N by rw [pow_succ]; ring]

    conv_lhs => rw [sum_range_add]; simp only [sum_range_add]
    have e1 : ∀ i ∈ range N, ∑ j ∈ range N, (if i < N + j then g i (N + j) else 0) =
        ∑ j ∈ range N, g i (N + j) := by
      intro i hi; simp only [mem_range] at hi
      exact sum_congr rfl fun j _ => if_pos (by omega)
    have e2 : ∀ i ∈ range N, ∑ j ∈ range N, (if N + i < j then g (N + i) j else 0) = 0 := by
      intro i _; exact sum_eq_zero fun j hj => by simp only [mem_range] at hj; rw [if_neg (by omega)]
    have e3 : ∀ i ∈ range N, ∑ j ∈ range N, (if N + i < N + j then g (N + i) (N + j) else 0) =
        ∑ j ∈ range N, (if i < j then g (N + i) (N + j) else 0) := by
      intro i _; exact sum_congr rfl fun j _ => by simp only [add_lt_add_iff_left]
    simp only [sum_add_distrib, sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, add_zero]
    rw [ih g, ih (fun i j => g (N + i) (N + j))]

    rw [sum_range_succ']
    simp only [pow_zero, range_one, sum_singleton, mul_zero, zero_add, zero_mul, one_mul]
    rw [show h + 1 - 0 - 1 = h by omega, ← hN]
    have e4 : ∀ a ∈ range h, ∑ x ∈ range (2 ^ (a+1)), ∑ i ∈ range (2^(h+1-(a+1)-1)),
          ∑ j ∈ range (2^(h+1-(a+1)-1)),
          g (2*x*2^(h+1-(a+1)-1) + i) ((2*x+1)*2^(h+1-(a+1)-1) + j) =
        ∑ x ∈ range (2 ^ a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
          g (2*x*2^(h-a-1) + i) ((2*x+1)*2^(h-a-1) + j) +
        ∑ x ∈ range (2 ^ a), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)),
          g (N + (2*x*2^(h-a-1) + i)) (N + ((2*x+1)*2^(h-a-1) + j)) := by
      intro a ha; simp only [mem_range] at ha
      rw [show h + 1 - (a+1) - 1 = h - a - 1 by omega, pow_succ, mul_two, sum_range_add]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have key := two_pow_split h a ha
      congr 1
      · calc 2 * (2^a + x) * 2^(h-a-1) + i = 2 * 2^a * 2^(h-a-1) + (2*x*2^(h-a-1) + i) := by ring
          _ = _ := by rw [key]
      · calc (2 * (2^a + x) + 1) * 2^(h-a-1) + j
              = 2 * 2^a * 2^(h-a-1) + ((2*x+1)*2^(h-a-1) + j) := by ring
          _ = _ := by rw [key]
    rw [sum_congr rfl e4, sum_add_distrib]
    simp only [sum_const_zero, zero_add]
    abel

theorem interval_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (lo s : ℕ) (hs : lo + s ≤ N) (g : ℕ → M) :
    ∑ i ∈ univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + s), g i.val =
      ∑ i ∈ range s, g (lo + i) := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if lo ≤ i ∧ i < lo + s then g i else 0),
    ← sum_filter]
  have : (range N).filter (fun i => lo ≤ i ∧ i < lo + s) = Ico lo (lo + s) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem sub_sum {M : Type*} [AddCommMonoid M] {N : ℕ} (I : Finset (Fin N)) (f : Fin N → M) :
    @Finset.sum {x : Fin N // @Membership.mem (Fin N) (Finset (Fin N)) SetLike.instMembership I x} M _
      (@univ _ (Finset.Subtype.fintype I)) (fun i => f i.val) = ∑ i ∈ I, f i :=
  Finset.sum_coe_sort I f

theorem splitTrace_eq {R : Type*} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) (I J L K : Finset (Fin N)) :
    splitTrace A B I J L K = ∑ i ∈ I, ∑ l ∈ L, ∑ j ∈ J, ∑ k ∈ K, A i k * B k j * A j l * B l i := by
  simp only [splitTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply, sum_mul]
  rw [sub_sum I (fun x => ∑ j : L, ∑ x_1 : J, ∑ i_1 : K, A x i_1.val * B i_1.val x_1.val * A x_1.val j.val * B j.val x)]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_sum L (fun j => ∑ x_1 : J, ∑ i_1 : K, A i i_1.val * B i_1.val x_1.val * A x_1.val j * B j i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sub_sum J (fun j => ∑ i_1 : K, A i i_1.val * B i_1.val j * A j l * B l i)]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_sum K (fun k => A i k * B k j * A j l * B l i)]

theorem splitTrace_intervals {R : Type*} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R)
    (i0 j0 l0 k0 s t : ℕ) (hi : i0 + s ≤ N) (hj : j0 + s ≤ N) (hl : l0 + t ≤ N) (hk : k0 + t ≤ N) :
    splitTrace A B (univ.filter (fun i : Fin N => i0 ≤ i.val ∧ i.val < i0 + s))
      (univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s))
      (univ.filter (fun i : Fin N => l0 ≤ i.val ∧ i.val < l0 + t))
      (univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t)) =
    ∑ i ∈ range s, ∑ j ∈ range s, ∑ l ∈ range t, ∑ k ∈ range t,
      nat2 A (i0 + i) (k0 + k) * nat2 B (k0 + k) (j0 + j) * nat2 A (j0 + j) (l0 + l) *
        nat2 B (l0 + l) (i0 + i) := by
  rw [splitTrace_eq]
  simp only [← nat2_apply]
  rw [interval_sum i0 s hi (fun i => ∑ l ∈ univ.filter (fun i : Fin N => l0 ≤ i.val ∧ i.val < l0 + t),
    ∑ j ∈ univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s),
    ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A i k.val * nat2 B k.val j.val * nat2 A j.val l.val * nat2 B l.val i)]
  refine sum_congr rfl fun i _ => ?_
  rw [interval_sum l0 t hl (fun l => ∑ j ∈ univ.filter (fun i : Fin N => j0 ≤ i.val ∧ i.val < j0 + s),
    ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A (i0 + i) k.val * nat2 B k.val j.val * nat2 A j.val l * nat2 B l (i0 + i))]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [interval_sum j0 s hj (fun j => ∑ k ∈ univ.filter (fun i : Fin N => k0 ≤ i.val ∧ i.val < k0 + t),
    nat2 A (i0 + i) k.val * nat2 B k.val j * nat2 A j (l0 + l) * nat2 B (l0 + l) (i0 + i))]
  refine sum_congr rfl fun j _ => ?_
  rw [interval_sum k0 t hk (fun k =>
    nat2 A (i0 + i) k * nat2 B k (j0 + j) * nat2 A (j0 + j) (l0 + l) * nat2 B (l0 + l) (i0 + i))]

def nodePair (h a x : ℕ) : Finset (Fin (2^h)) × Finset (Fin (2^h)) :=
  (univ.filter (fun i : Fin (2^h) => 2*x*2^(h-a-1) ≤ i.val ∧ i.val < (2*x+1)*2^(h-a-1)),
   univ.filter (fun i : Fin (2^h) => (2*x+1)*2^(h-a-1) ≤ i.val ∧ i.val < (2*x+2)*2^(h-a-1)))

theorem node_bound (h a x : ℕ) (ha : a < h) (hx : x < 2^a) : (2*x+2) * 2^(h-a-1) ≤ 2^h := by
  rw [← two_pow_split h a ha]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nodePair_inj (h a x a' x' : ℕ) (ha : a < h) (hx : x < 2^a) (ha' : a' < h) (hx' : x' < 2^a')
    (heq : nodePair h a x = nodePair h a' x') : a = a' ∧ x = x' := by
  have hI := congrArg Prod.fst heq
  simp only [nodePair] at hI
  set s := 2^(h-a-1) with hs
  set s' := 2^(h-a'-1) with hs'
  have spos : 0 < s := by positivity
  have spos' : 0 < s' := by positivity
  have b1 := node_bound h a x ha hx
  have b2 := node_bound h a' x' ha' hx'
  have m := fun (e : ℕ) (he : e < 2^h) => (Finset.ext_iff.mp hI ⟨e, he⟩)
  simp only [mem_filter, mem_univ, true_and] at m
  have E1 : 2*x*s = 2*(x*s) := by ring
  have E2 : (2*x+1)*s = 2*(x*s) + s := by ring
  have E3 : (2*x+2)*s = 2*(x*s) + s + s := by ring
  have E1' : 2*x'*s' = 2*(x'*s') := by ring
  have E2' : (2*x'+1)*s' = 2*(x'*s') + s' := by ring
  have E3' : (2*x'+2)*s' = 2*(x'*s') + s' + s' := by ring
  rw [E3] at b1; rw [E3'] at b2
  have m1 := m (2*x*s) (by omega)
  have m2 := m (2*x'*s') (by omega)
  have m3 := m ((2*x+1)*s - 1) (by omega)
  have m4 := m ((2*x'+1)*s' - 1) (by omega)
  rw [E1, E2, E1', E2'] at m1 m2 m3 m4
  have hss : s = s' := by omega
  have hP : x * s = x' * s' := by omega
  have hxx : x = x' := by
    rw [← hss] at hP; exact Nat.eq_of_mul_eq_mul_right spos hP
  refine ⟨?_, hxx⟩
  have := Nat.pow_right_injective (le_refl 2) hss
  omega

theorem sum_intervalSplits {M : Type*} [AddCommMonoid M] (h : ℕ)
    (F : Finset (Fin (2^h)) × Finset (Fin (2^h)) → M) :
    ∑ p ∈ intervalSplits h, F p = ∑ a ∈ range h, ∑ x ∈ range (2^a), F (nodePair h a x) := by
  have hdef : intervalSplits h = (range h).biUnion fun a => (range (2^a)).image (nodePair h a) := rfl
  rw [hdef, sum_biUnion]
  · refine sum_congr rfl fun a ha => ?_
    rw [sum_image]
    intro x hx x' hx' heq
    simp only [coe_range, Set.mem_Iio, mem_range] at ha hx hx'
    exact (nodePair_inj h a x a x' ha hx ha hx' heq).2
  · intro a ha a' ha' hne
    simp only [coe_range, Set.mem_Iio] at ha ha'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [mem_image, mem_range] at hp hp'
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨x', hx', heq⟩ := hp'
    exact hne (nodePair_inj h a' x' a x ha' hx' ha hx heq).1.symm

end MD

open MD

theorem crossedSum_dyadicPadding {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    crossedSum (dyadicPadding A) (dyadicPadding B) = crossedSum A B := by
  have hn := le_paddingSize n
  rw [crossedSum_nat, crossedSum_nat]
  rw [sum_range_pad hn]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_range_pad hn]
    · refine sum_congr rfl fun j hj => ?_
      rw [sum_range_pad hn]
      · refine sum_congr rfl fun k hk => ?_
        rw [sum_range_pad hn]
        · refine sum_congr rfl fun l hl => ?_
          simp only [mem_range] at hi hj hk hl
          simp only [nat2_pad]
          simp [show ¬ n ≤ i by omega, show ¬ n ≤ j by omega, show ¬ n ≤ k by omega,
            show ¬ n ≤ l by omega]
        · intro l hl _
          exact pad_vanish A B i j k l (by omega)
      · intro k hk _
        exact sum_eq_zero fun l _ => pad_vanish A B i j k l (by omega)
    · intro j hj _
      exact sum_eq_zero fun k _ => sum_eq_zero fun l _ => pad_vanish A B i j k l (by omega)
  · intro i hi _
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => sum_eq_zero fun l _ =>
      pad_vanish A B i j k l (by omega)

theorem crossedSum_eq_levels {R : Type*} [CommRing R] (h : ℕ)
    (A B : Matrix (Fin (2^h)) (Fin (2^h)) R) :
    crossedSum A B = ∑ a ∈ range h, ∑ x ∈ range (2^a), ∑ b ∈ range h, ∑ y ∈ range (2^b),
      trTerm (nat2 A) (nat2 B) h a x b y := by
  rw [crossedSum_nat]
  set f : ℕ → ℕ → ℕ → ℕ → R := fun i j k l => nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i
    with hf
  have e1 : ∀ i j, (∑ k ∈ range (2^h), ∑ l ∈ range (2^h),
      if i < j ∧ l < k then nat2 A i k * nat2 B k j * nat2 A j l * nat2 B l i else 0) =
      if i < j then ∑ l ∈ range (2^h), ∑ k ∈ range (2^h), (if l < k then f i j k l else 0) else 0 := by
    intro i j
    split_ifs with hij
    · rw [sum_comm]; simp [hij, hf]
    · simp [hij]
  simp only [e1]
  rw [pairs_partition]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  simp only [pairs_partition h (fun l k => f _ _ k l)]
  calc _ = ∑ i ∈ range (2^(h-a-1)), ∑ b ∈ range h, ∑ j ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), _ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b ∈ range h, ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), _ :=
        sum_comm
    _ = ∑ b ∈ range h, ∑ i ∈ range (2^(h-a-1)), ∑ y ∈ range (2^b), ∑ j ∈ range (2^(h-a-1)), _ :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b ∈ range h, ∑ y ∈ range (2^b), ∑ i ∈ range (2^(h-a-1)), ∑ j ∈ range (2^(h-a-1)), _ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
      simp only [trTerm, hf]

theorem trTerm_eq_rowForm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) :
    trTerm A B h a x b y =
      let s := 2 ^ (h - a - 1)
      let t := 2 ^ (h - b - 1)
      ∑ i ∈ range s, ∑ j ∈ range s,
        (∑ k ∈ range t, A (2*x*s + i) ((2*y+1)*t + k) * B ((2*y+1)*t + k) ((2*x+1)*s + j)) *
        (∑ l ∈ range t, A ((2*x+1)*s + j) (2*y*t + l) * B (2*y*t + l) (2*x*s + i)) := by
  simp only [trTerm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_mul_sum, sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trTerm_eq_colForm {R : Type*} [CommRing R] (A B : ℕ → ℕ → R) (h a x b y : ℕ) :
    trTerm A B h a x b y =
      let s := 2 ^ (h - a - 1)
      let t := 2 ^ (h - b - 1)
      ∑ k ∈ range t, ∑ l ∈ range t,
        (∑ j ∈ range s, B ((2*y+1)*t + k) ((2*x+1)*s + j) * A ((2*x+1)*s + j) (2*y*t + l)) *
        (∑ i ∈ range s, B (2*y*t + l) (2*x*s + i) * A (2*x*s + i) ((2*y+1)*t + k)) := by
  simp only [trTerm, sum_mul_sum]
  rw [sum4_rev]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem uncrossedSum_eq_products {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    uncrossedSum A B =
      let X : Matrix (Fin n) (Fin n) R := fun i k => A i k * B k i
      let U : Matrix (Fin n) (Fin n) R := fun i j => if i < j then 1 else 0
      let L : Matrix (Fin n) (Fin n) R := fun l k => if l < k then 1 else 0
      ∑ j, ∑ l, X j l * (L * (X.transpose * U)) l j :=
  uncrossed_aux A B _ _ _ rfl rfl rfl

theorem dyadicPadding_inv {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) :
    (dyadicPadding A)⁻¹ = dyadicPadding A⁻¹ := by
  have hn := le_paddingSize n
  apply Matrix.inv_eq_right_inv
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e1 : ∀ k : Fin (paddingSize n), dyadicPadding A ⟨i, hi⟩ k * dyadicPadding A⁻¹ k ⟨j, hj⟩ =
      (fun k : ℕ => nat2 (dyadicPadding A) i k * nat2 (dyadicPadding A⁻¹) k j) k.val := by
    intro k; simp only [← nat2_apply]
  rw [sum_congr rfl fun k _ => e1 k, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => nat2 (dyadicPadding A) i k * nat2 (dyadicPadding A⁻¹) k j)]
  by_cases hin : i < n
  · rw [sum_range_pad hn]
    swap
    · intro k hk _; rw [pad_z A i k (Or.inr hk) (by omega)]; ring
    by_cases hjn : j < n
    · have := congrFun (congrFun hAB ⟨i, hin⟩) ⟨j, hjn⟩
      have h2 : ∑ k ∈ range n, nat2 A i k * nat2 A⁻¹ k j =
          ∑ k : Fin n, A ⟨i, hin⟩ k * A⁻¹ k ⟨j, hjn⟩ := by
        rw [← Fin.sum_univ_eq_sum_range]; refine sum_congr rfl fun k _ => ?_; simp [nat2, hin, hjn]
      rw [Matrix.mul_apply, Matrix.one_apply, ← h2] at this
      simp only [Fin.mk.injEq] at this ⊢
      rw [← this]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk
      rw [nat2_pad, nat2_pad, if_neg (by omega), if_neg (by omega)]
    · rw [sum_eq_zero]
      · rw [if_neg]; simp only [Fin.mk.injEq]; omega
      · intro k hk; simp only [mem_range] at hk
        rw [pad_z A⁻¹ k j (Or.inr (by omega)) (by omega)]; ring
  · rw [sum_eq_single i]
    · rw [nat2_pad, if_pos ⟨by omega, rfl, hi⟩, one_mul, nat2_pad]
      have : nat2 A⁻¹ i j = 0 := by unfold nat2; rw [dif_neg]; omega
      rw [this]
      by_cases e : i = j
      · subst e; simp [hi]; omega
      · simp [e]
    · intro k _ hk; rw [pad_z A i k (Or.inl (by omega)) (Ne.symm hk)]; ring
    · intro h; simp at h; omega

namespace MD

theorem splitTrace_nodePair {R : Type*} [CommRing R] (h : ℕ) (A B : Matrix (Fin (2^h)) (Fin (2^h)) R)
    (a x b y : ℕ) (ha : a < h) (hx : x < 2^a) (hb : b < h) (hy : y < 2^b) :
    splitTrace A B (nodePair h a x).1 (nodePair h a x).2 (nodePair h b y).1 (nodePair h b y).2 =
      trTerm (nat2 A) (nat2 B) h a x b y := by
  have b1 := node_bound h a x ha hx
  have b2 := node_bound h b y hb hy
  simp only [nodePair]
  set s := 2^(h-a-1) with hs
  set t := 2^(h-b-1) with ht
  have hI : univ.filter (fun i : Fin (2^h) => 2*x*s ≤ i.val ∧ i.val < (2*x+1)*s) =
      univ.filter (fun i : Fin (2^h) => 2*x*s ≤ i.val ∧ i.val < 2*x*s + s) := by
    rw [show (2*x+1)*s = 2*x*s + s by ring]
  have hL : univ.filter (fun i : Fin (2^h) => 2*y*t ≤ i.val ∧ i.val < (2*y+1)*t) =
      univ.filter (fun i : Fin (2^h) => 2*y*t ≤ i.val ∧ i.val < 2*y*t + t) := by
    rw [show (2*y+1)*t = 2*y*t + t by ring]
  rw [hI, hL, show (2*x+2)*s = (2*x+1)*s + s by ring, show (2*y+2)*t = (2*y+1)*t + t by ring]
  rw [splitTrace_intervals A B (2*x*s) ((2*x+1)*s) (2*y*t) ((2*y+1)*t) s t
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
  rfl

end MD

theorem crossed_sum_trace_decomposition {R : Type*} [CommRing R] [CharP R 2]
    (h : ℕ) (A : Matrix (Fin (2^h)) (Fin (2^h)) R) (hA : IsUnit A.det) :
    crossedSum A A⁻¹ =
      ∑ IJ ∈ intervalSplits h, ∑ LK ∈ intervalSplits h,
        splitTrace A A⁻¹ IJ.1 IJ.2 LK.1 LK.2 := by
  rw [crossedSum_eq_levels, sum_intervalSplits]
  refine sum_congr rfl fun a ha => sum_congr rfl fun x hx => ?_
  rw [sum_intervalSplits]
  refine sum_congr rfl fun b hb => sum_congr rfl fun y hy => ?_
  simp only [mem_range] at ha hx hb hy
  rw [splitTrace_nodePair h A A⁻¹ a x b y ha hx hb hy]

end OPS
end

section
set_option autoImplicit false
open Finset

namespace OPS.ME
open OddPermSum.Evaluation Matrix

variable {F : Type*} [Field F]

theorem fin_det_congr {n m : ℕ} (h : n = m) (f : ℕ → ℕ → F) :
    Matrix.det (fun a b : Fin n => f a b) = Matrix.det (fun a b : Fin m => f a b) := by
  subst h; rfl

theorem block_mul_inv {r1 r2 : ℕ} (Z11 B1 : Matrix (Fin r1) (Fin r1) F)
    (Z12 : Matrix (Fin r1) (Fin r2) F) (Z21 : Matrix (Fin r2) (Fin r1) F)
    (Z22 B2 : Matrix (Fin r2) (Fin r2) F) (h1 : Z11 * B1 = 1)
    (h2 : (Z22 - Z21 * B1 * Z12) * B2 = 1) :
    fromBlocks Z11 Z12 Z21 Z22 * fromBlocks (B1 + B1 * Z12 * B2 * (Z21 * B1))
      (-(B1 * Z12 * B2)) (-(B2 * (Z21 * B1))) B2 = 1 := by
  have h2' : Z22 * B2 = 1 + Z21 * B1 * Z12 * B2 := by
    rw [Matrix.sub_mul] at h2; rw [← h2]; abel
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul]; abel
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.one_mul]; abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, h2', Matrix.add_mul, Matrix.one_mul]; abel
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, h2']; abel

theorem rm_leaf_none (A : ℕ → ℕ → F) (c : ℕ) (R : RMRes F)
    (hr : R.r = 0) (hd : R.det = 1) (h : ∀ j < c, A 0 j = 0) : RMValid A 1 c R := by
  obtain ⟨r, rows, cols, inv, det⟩ := R
  simp only at hr hd; subst hr hd
  constructor <;> dsimp only
  · omega
  · omega
  all_goals try (intro a ha; omega)
  · exact Matrix.det_isEmpty
  · intro i hi; refine ⟨fun _ => 0, fun j hj => ?_⟩
    have : i = 0 := by omega
    subst this; simp [h j hj]

theorem rm_leaf_some (A : ℕ → ℕ → F) (c j0 : ℕ) (hj : j0 < c)
    (hx : A 0 j0 ≠ 0) (R : RMRes F) (hr : R.r = 1) (hrow : R.rows 0 = 0) (hcol : R.cols 0 = j0)
    (hinv : R.inv 0 0 = (A 0 j0)⁻¹) (hd : R.det = A 0 j0) : RMValid A 1 c R := by
  obtain ⟨r, rows, cols, inv, det⟩ := R
  simp only at hr hd hrow hcol hinv; subst hr hd
  constructor <;> dsimp only
  · omega
  · omega
  · intro a ha; have : a = 0 := by omega
    subst this; simp [hrow]
  · intro a ha; have : a = 0 := by omega
    subst this; simp [hcol, hj]
  · intro a ha b hb _; omega
  · intro a ha b hb _; omega
  · intro a ha b hb; have : a = 0 := by omega
    have : b = 0 := by omega
    subst a b; simp [hrow, hcol, hinv, hx]
  · intro a ha b hb; have : a = 0 := by omega
    have : b = 0 := by omega
    subst a b; simp [hrow, hcol, hinv, hx]
  · show Matrix.det (fun a b : Fin 1 => A (rows a) (cols b)) = _
    refine (Matrix.det_fin_one _).trans ?_; simp [hrow, hcol]
  · intro i hi; refine ⟨fun _ => 1, fun j hj => ?_⟩
    have : i = 0 := by omega
    subst this; simp [hrow]

theorem cover (c c' r1 : ℕ) (cols comp : ℕ → ℕ) (hc' : c' + r1 = c)
    (hcols_lt : ∀ a < r1, cols a < c) (hcols_inj : ∀ a < r1, ∀ b < r1, cols a = cols b → a = b)
    (hcomp_lt : ∀ a < c', comp a < c) (hne : ∀ a < c', ∀ b < r1, comp a ≠ cols b)
    (hinj : ∀ a < c', ∀ b < c', comp a = comp b → a = b) :
    ∀ j < c, (∃ b < r1, cols b = j) ∨ (∃ a < c', comp a = j) := by
  intro j hj
  by_contra hcon
  push Not at hcon
  have hsub : (range r1).image cols ∪ (range c').image comp ⊆ (range c).erase j := by
    intro x hx
    simp only [mem_union, mem_image, mem_range] at hx
    simp only [mem_erase, mem_range]
    rcases hx with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ⟨hcon.1 b hb, hcols_lt b hb⟩
    · exact ⟨hcon.2 a ha, hcomp_lt a ha⟩
  have hdisj : Disjoint ((range r1).image cols) ((range c').image comp) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_range] at hx hx'
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨a, ha, he⟩ := hx'
    exact hne a ha b hb he
  have h1 : ((range r1).image cols).card = r1 := by
    rw [card_image_of_injOn]; · simp
    intro a ha b hb hab; exact hcols_inj a (by simpa using ha) b (by simpa using hb) hab
  have h2 : ((range c').image comp).card = c' := by
    rw [card_image_of_injOn]; · simp
    intro a ha b hb hab; exact hinj a (by simpa using ha) b (by simpa using hb) hab
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h1, h2, card_erase_of_mem (by simpa using hj)] at this
  simp at this; omega

theorem rm_merge (P : ℕ → ℕ → F) (h c c' : ℕ) (L : RMRes F)
    (hL : RMValid P h c L) (comp : ℕ → ℕ) (hc' : c' + L.r = c)
    (hcomp_lt : ∀ a < c', comp a < c) (hcomp_ne : ∀ a < c', ∀ b < L.r, comp a ≠ L.cols b)
    (hcomp_inj : ∀ a < c', ∀ b < c', comp a = comp b → a = b)
    (X : ℕ → ℕ → F)
    (hX : ∀ i < h, ∀ j < L.r, X i j = ∑ k ∈ range L.r, P (h + i) (L.cols k) * L.inv k j)
    (S : ℕ → ℕ → F)
    (hS : ∀ i < h, ∀ j < c', S i j = P (h + i) (comp j) - ∑ a ∈ range L.r, X i a * P (L.rows a) (comp j))
    (Rr : RMRes F) (hR : RMValid S h c' Rr)
    (W W2 W3 V : ℕ → ℕ → F)
    (hW : ∀ i < L.r, ∀ j < Rr.r, W i j = ∑ k ∈ range L.r, L.inv i k * P (L.rows k) (comp (Rr.cols j)))
    (hW2 : ∀ i < L.r, ∀ j < Rr.r, W2 i j = ∑ k ∈ range Rr.r, W i k * Rr.inv k j)
    (hW3 : ∀ i < L.r, ∀ j < L.r, W3 i j = ∑ k ∈ range Rr.r, W2 i k * X (Rr.rows k) j)
    (hV : ∀ i < Rr.r, ∀ j < L.r, V i j = ∑ k ∈ range Rr.r, Rr.inv i k * X (Rr.rows k) j)
    (R' : RMRes F) (hr : R'.r = L.r + Rr.r)
    (hrows : ∀ a < R'.r, R'.rows a = if a < L.r then L.rows a else h + Rr.rows (a - L.r))
    (hcols : ∀ a < R'.r, R'.cols a = if a < L.r then L.cols a else comp (Rr.cols (a - L.r)))
    (hinv : ∀ a < R'.r, ∀ b < R'.r, R'.inv a b =
      if a < L.r then (if b < L.r then L.inv a b + W3 a b else - W2 a (b - L.r))
      else (if b < L.r then - V (a - L.r) b else Rr.inv (a - L.r) (b - L.r)))
    (hdet : R'.det = L.det * Rr.det) :
    RMValid P (2 * h) c R' := by
  obtain ⟨r', rows', cols', inv', det'⟩ := R'
  simp only at hr hrows hcols hinv hdet
  subst hr hdet
  have hLm := hL.r_le_m; have hRm := hR.r_le_m; have hRc := hR.r_le_c

  let Z11 : Matrix (Fin L.r) (Fin L.r) F := fun a b => P (L.rows a) (L.cols b)
  let B1 : Matrix (Fin L.r) (Fin L.r) F := fun a b => L.inv a b
  let Z12 : Matrix (Fin L.r) (Fin Rr.r) F := fun a b => P (L.rows a) (comp (Rr.cols b))
  let Z21 : Matrix (Fin Rr.r) (Fin L.r) F := fun a b => P (h + Rr.rows a) (L.cols b)
  let Z22 : Matrix (Fin Rr.r) (Fin Rr.r) F := fun a b => P (h + Rr.rows a) (comp (Rr.cols b))
  let B2 : Matrix (Fin Rr.r) (Fin Rr.r) F := fun a b => Rr.inv a b
  let Sc : Matrix (Fin Rr.r) (Fin Rr.r) F := fun a b => S (Rr.rows a) (Rr.cols b)
  have h1 : Z11 * B1 = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hL.mul_inv a a.2 b b.2
    rw [Finset.sum_range] at this
    simpa [Fin.ext_iff] using this
  let Xm : Matrix (Fin Rr.r) (Fin L.r) F := fun a b => X (Rr.rows a) b
  have hXm : Xm = Z21 * B1 := by
    ext a b
    rw [Matrix.mul_apply]
    exact (hX _ (hR.rows_lt a a.2) _ b.2).trans (Finset.sum_range _)
  have hSc : Sc = Z22 - Z21 * B1 * Z12 := by
    ext a b
    rw [Matrix.sub_apply, Matrix.mul_apply]
    show S (Rr.rows a) (Rr.cols b) = P _ _ - _
    rw [hS _ (hR.rows_lt a a.2) _ (hR.cols_lt b b.2), Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hXm]
  have h2 : (Z22 - Z21 * B1 * Z12) * B2 = 1 := by
    rw [← hSc]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hR.mul_inv a a.2 b b.2
    rw [Finset.sum_range] at this
    simpa [Fin.ext_iff] using this
  let Wm : Matrix (Fin L.r) (Fin Rr.r) F := fun a b => W a b
  let W2m : Matrix (Fin L.r) (Fin Rr.r) F := fun a b => W2 a b
  let W3m : Matrix (Fin L.r) (Fin L.r) F := fun a b => W3 a b
  let Vm : Matrix (Fin Rr.r) (Fin L.r) F := fun a b => V a b
  have hWm : Wm = B1 * Z12 := by
    ext a b; rw [Matrix.mul_apply]; exact (hW _ a.2 _ b.2).trans (Finset.sum_range _)
  have hW2m : W2m = B1 * Z12 * B2 := by
    rw [← hWm]; ext a b; rw [Matrix.mul_apply]; exact (hW2 _ a.2 _ b.2).trans (Finset.sum_range _)
  have hW3m : W3m = B1 * Z12 * B2 * (Z21 * B1) := by
    rw [← hW2m, ← hXm]; ext a b; rw [Matrix.mul_apply]; exact (hW3 _ a.2 _ b.2).trans (Finset.sum_range _)
  have hVm : Vm = B2 * (Z21 * B1) := by
    rw [← hXm]; ext a b; rw [Matrix.mul_apply]; exact (hV _ a.2 _ b.2).trans (Finset.sum_range _)
  let e : Fin L.r ⊕ Fin Rr.r ≃ Fin (L.r + Rr.r) := finSumFinEquiv
  let ZZ : Matrix (Fin (L.r + Rr.r)) (Fin (L.r + Rr.r)) F := fun a b => P (rows' a) (cols' b)
  let II : Matrix (Fin (L.r + Rr.r)) (Fin (L.r + Rr.r)) F := fun a b => inv' a b
  have hZZ : ZZ.submatrix e e = Matrix.fromBlocks Z11 Z12 Z21 Z22 := by
    ext (a | a) (b | b)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      show P (rows' (e (Sum.inl a))) (cols' (e (Sum.inl b))) = P (L.rows a) (L.cols b)
      simp only [e, finSumFinEquiv_apply_left, Fin.val_castAdd]
      rw [hrows _ (by omega), hcols _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
      show P (rows' (e (Sum.inl a))) (cols' (e (Sum.inr b))) = P (L.rows a) (comp (Rr.cols b))
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [hrows _ (by omega), hcols _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
      show P (rows' (e (Sum.inr a))) (cols' (e (Sum.inl b))) = P (h + Rr.rows a) (L.cols b)
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [hrows _ (by omega), hcols _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      show P (rows' (e (Sum.inr a))) (cols' (e (Sum.inr b))) = P (h + Rr.rows a) (comp (Rr.cols b))
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [hrows _ (by omega), hcols _ (by omega)]; simp
  have hII : II.submatrix e e = Matrix.fromBlocks (B1 + B1 * Z12 * B2 * (Z21 * B1))
      (-(B1 * Z12 * B2)) (-(B2 * (Z21 * B1))) B2 := by
    rw [← hW3m, ← hW2m, ← hVm]
    ext (a | a) (b | b)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply]
      show inv' (e (Sum.inl a)) (e (Sum.inl b)) = L.inv a b + W3 a b
      simp only [e, finSumFinEquiv_apply_left, Fin.val_castAdd]
      rw [hinv _ (by omega) _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
      show inv' (e (Sum.inl a)) (e (Sum.inr b)) = -W2 a b
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [hinv _ (by omega) _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      show inv' (e (Sum.inr a)) (e (Sum.inl b)) = -V a b
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [hinv _ (by omega) _ (by omega)]; simp
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      show inv' (e (Sum.inr a)) (e (Sum.inr b)) = Rr.inv a b
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [hinv _ (by omega) _ (by omega)]; simp
  have hmul : ZZ * II = 1 := by
    have : (ZZ * II).submatrix e e = 1 := by
      rw [← Matrix.submatrix_mul_equiv ZZ II e e e, hZZ, hII]
      exact block_mul_inv Z11 B1 Z12 Z21 Z22 B2 h1 h2
    have h3 := congrArg (fun M => M.submatrix e.symm e.symm) this
    simpa using h3
  have hmul' : II * ZZ = 1 := mul_eq_one_comm.mp hmul
  have hcov := cover c c' L.r L.cols comp hc' hL.cols_lt hL.cols_inj hcomp_lt hcomp_ne hcomp_inj
  constructor <;> dsimp only
  · omega
  · omega
  · intro a ha; rw [hrows a ha]; split_ifs with h0
    · have := hL.rows_lt a h0; omega
    · have := hR.rows_lt (a - L.r) (by omega); omega
  · intro a ha; rw [hcols a ha]; split_ifs with h0
    · exact hL.cols_lt a h0
    · exact hcomp_lt _ (hR.cols_lt _ (by omega))
  · intro a ha b hb hab; rw [hrows a ha, hrows b hb] at hab
    split_ifs at hab with h0 h3 h3
    · exact hL.rows_inj a h0 b h3 hab
    · have := hL.rows_lt a h0; omega
    · have := hL.rows_lt b h3; omega
    · have := hR.rows_inj (a - L.r) (by omega) (b - L.r) (by omega) (by omega); omega
  · intro a ha b hb hab; rw [hcols a ha, hcols b hb] at hab
    split_ifs at hab with h0 h3 h3
    · exact hL.cols_inj a h0 b h3 hab
    · exact absurd hab.symm (hcomp_ne _ (hR.cols_lt _ (by omega)) a h0)
    · exact absurd hab (hcomp_ne _ (hR.cols_lt _ (by omega)) b h3)
    · have := hcomp_inj _ (hR.cols_lt _ (by omega)) _ (hR.cols_lt _ (by omega)) hab
      have := hR.cols_inj (a - L.r) (by omega) (b - L.r) (by omega) this; omega
  · intro a ha b hb
    have := congrFun (congrFun hmul ⟨a, ha⟩) ⟨b, hb⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Finset.sum_range]; simpa [Fin.ext_iff] using this
  · intro a ha b hb
    have := congrFun (congrFun hmul' ⟨a, ha⟩) ⟨b, hb⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Finset.sum_range]; simpa [Fin.ext_iff] using this
  · let _ : Invertible Z11 := invertibleOfRightInverse (a := Z11) (b := B1) h1
    show Matrix.det ZZ = L.det * Rr.det
    rw [← Matrix.det_submatrix_equiv_self e ZZ, hZZ, Matrix.det_fromBlocks₁₁]
    have hinvB : ⅟Z11 = B1 := rfl
    rw [hinvB, ← hSc, ← hL.det_eq, ← hR.det_eq]
  · intro i hi
    by_cases hih : i < h
    · obtain ⟨coef, hcoef⟩ := hL.span i hih
      refine ⟨fun b => if b < L.r then coef b else 0, fun j hj => ?_⟩
      rw [Finset.sum_range_add, hcoef j hj]
      beta_reduce
      rw [Finset.sum_eq_zero (s := range Rr.r) (fun x _ => by simp), add_zero]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [mem_range] at hb; rw [if_pos hb, hrows b (by omega), if_pos hb]
    · obtain ⟨i', hii⟩ : ∃ i', i = h + i' := ⟨i - h, by omega⟩
      have hi' : i' < h := by omega
      obtain ⟨d, hd⟩ := hR.span i' hi'
      let T : ℕ → ℕ → F := fun i'' j => P (h + i'') j - ∑ b ∈ range L.r, X i'' b * P (L.rows b) j
      have hT0 : ∀ i'' < h, ∀ b0 < L.r, T i'' (L.cols b0) = 0 := by
        intro i'' hi'' b0 hb0
        have : ∑ b ∈ range L.r, X i'' b * P (L.rows b) (L.cols b0) = P (h + i'') (L.cols b0) := by
          calc ∑ b ∈ range L.r, X i'' b * P (L.rows b) (L.cols b0)
              = ∑ b ∈ range L.r, ∑ k ∈ range L.r,
                  P (h + i'') (L.cols k) * (L.inv k b * P (L.rows b) (L.cols b0)) := by
                refine sum_congr rfl (fun b hb => ?_)
                rw [hX _ hi'' _ (mem_range.1 hb), sum_mul]
                exact sum_congr rfl (fun k _ => by ring)
            _ = ∑ k ∈ range L.r, P (h + i'') (L.cols k) *
                  ∑ b ∈ range L.r, L.inv k b * P (L.rows b) (L.cols b0) := by
                rw [sum_comm]; exact sum_congr rfl (fun k _ => by rw [mul_sum])
            _ = ∑ k ∈ range L.r, P (h + i'') (L.cols k) * (if k = b0 then 1 else 0) := by
                exact sum_congr rfl (fun k hk => by rw [hL.inv_mul k (mem_range.1 hk) b0 hb0])
            _ = P (h + i'') (L.cols b0) := by simp [hb0]
        simp only [T]; rw [this, sub_self]
      have hTc : ∀ i'' < h, ∀ a0 < c', T i'' (comp a0) = S i'' a0 := by
        intro i'' hi'' a0 ha0; simp only [T]; rw [hS _ hi'' _ ha0]
      have hclaim : ∀ j < c, T i' j = ∑ a ∈ range Rr.r, d a * T (Rr.rows a) j := by
        intro j hj
        rcases hcov j hj with ⟨b0, hb0, rfl⟩ | ⟨a0, ha0, rfl⟩
        · rw [hT0 _ hi' _ hb0]; symm
          exact sum_eq_zero (fun a ha => by rw [hT0 _ (hR.rows_lt a (mem_range.1 ha)) _ hb0, mul_zero])
        · rw [hTc _ hi' _ ha0, hd a0 ha0]
          exact sum_congr rfl (fun a ha => by rw [hTc _ (hR.rows_lt a (mem_range.1 ha)) _ ha0])
      refine ⟨fun b => if b < L.r then X i' b - ∑ a ∈ range Rr.r, d a * X (Rr.rows a) b
        else d (b - L.r), fun j hj => ?_⟩
      have hPT : P i j = T i' j + ∑ b ∈ range L.r, X i' b * P (L.rows b) j := by
        simp only [T]; rw [hii]; ring
      rw [hPT, hclaim j hj, Finset.sum_range_add]
      beta_reduce
      rw [Finset.sum_congr rfl (fun x hx => by
        have := mem_range.1 hx
        rw [if_pos this, hrows x (by omega), if_pos this] :
        ∀ x ∈ range L.r, (if x < L.r then X i' x - ∑ a ∈ range Rr.r, d a * X (Rr.rows a) x
          else d (x - L.r)) * P (rows' x) j
          = (X i' x - ∑ a ∈ range Rr.r, d a * X (Rr.rows a) x) * P (L.rows x) j)]
      rw [Finset.sum_congr rfl (fun x hx => by
        have := mem_range.1 hx
        rw [if_neg (by omega), hrows _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left] :
        ∀ x ∈ range Rr.r, (if L.r + x < L.r then X i' (L.r + x) - ∑ a ∈ range Rr.r, d a * X (Rr.rows a) (L.r + x)
          else d (L.r + x - L.r)) * P (rows' (L.r + x)) j
          = d x * P (h + Rr.rows x) j)]
      simp only [T, mul_sub, sub_mul, sum_sub_distrib, mul_sum, sum_mul]
      rw [Finset.sum_comm (s := range Rr.r) (t := range L.r)]
      simp only [mul_assoc]
      ring

theorem rows_lt_of_nat2 {n N : ℕ} (A : Matrix (Fin n) (Fin n) F) (R : RMRes F)
    (hR : RMValid (nat2 A) N n R) : ∀ a < R.r, R.rows a < n := by
  intro a ha
  by_contra hcon
  have := hR.mul_inv a ha a ha
  rw [if_pos rfl, Finset.sum_eq_zero (fun k _ => by simp [nat2, hcon])] at this
  exact zero_ne_one this

theorem rm_top_rank {n N : ℕ} (A : Matrix (Fin n) (Fin n) F) (hN : n ≤ N)
    (R : RMRes F) (hR : RMValid (nat2 A) N n R) :
    R.r = A.rank ∧ (∀ a < R.r, R.rows a < n) := by
  have hrl := rows_lt_of_nat2 A R hR
  refine ⟨?_, hrl⟩
  let p : Fin R.r → Fin n := fun a => ⟨R.rows a, hrl a a.2⟩
  let q : Fin R.r → Fin n := fun a => ⟨R.cols a, hR.cols_lt a a.2⟩
  let Bm : Matrix (Fin R.r) (Fin R.r) F := fun a b => R.inv a b
  have hZB : A.submatrix p q * Bm = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hR.mul_inv a a.2 b b.2
    rw [Finset.sum_range] at this
    simp only [nat2, p, q, Matrix.submatrix_apply] at this ⊢
    simpa [Fin.ext_iff, hrl a a.2, hR.cols_lt] using this
  have hrZ : (A.submatrix p q).rank = R.r := by
    rw [Matrix.rank_of_isUnit _ ⟨⟨_, Bm, hZB, mul_eq_one_comm.mp hZB⟩, rfl⟩, Fintype.card_fin]
  apply le_antisymm
  · rw [← hrZ]; exact Matrix.rank_submatrix_le A p q
  · choose coef hcoef using hR.span
    let Lc : Matrix (Fin n) (Fin R.r) F := fun i a => coef i (by omega) a
    have hA : A = Lc * A.submatrix p id := by
      ext i j
      rw [Matrix.mul_apply]
      have := hcoef i (by omega) j j.2
      simp only [nat2, i.2, j.2, and_self, dite_true] at this
      rw [this, Finset.sum_range]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp [p, Lc, hrl a a.2]
    calc A.rank = (Lc * A.submatrix p id).rank := by rw [← hA]
      _ ≤ Lc.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin R.r) := Matrix.rank_le_card_width _
      _ = R.r := Fintype.card_fin _

theorem rm_top_inverse [CharP F 2] {m N : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (R : RMRes F) (hR : RMValid (nat2 A) N m R) (hr : R.r = m)
    (ri ci : ℕ → ℕ) (hri : ∀ j < m, ri j < m ∧ R.rows (ri j) = j)
    (hci : ∀ i < m, ci i < m ∧ R.cols (ci i) = i) :
    IsUnit A.det ∧ A.det = R.det ∧ ∀ i j : Fin m, A⁻¹ i j = R.inv (ci i) (ri j) := by
  have hrl := rows_lt_of_nat2 A R hR
  obtain ⟨r, rows, cols, inv, det⟩ := R
  simp only at hr hri hci hrl
  subst hr
  have hcl : ∀ a < r, cols a < r := hR.cols_lt
  let p : Fin r → Fin r := fun a => ⟨rows a, hrl a a.2⟩
  let q : Fin r → Fin r := fun a => ⟨cols a, hcl a a.2⟩
  have hp : Function.Injective p := fun a b hab =>
    Fin.ext (hR.rows_inj a a.2 b b.2 (by simpa [p, Fin.ext_iff] using hab))
  have hq : Function.Injective q := fun a b hab =>
    Fin.ext (hR.cols_inj a a.2 b b.2 (by simpa [q, Fin.ext_iff] using hab))
  let ρ : Fin r ≃ Fin r := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  let γ : Fin r ≃ Fin r := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq)
  let Bm : Matrix (Fin r) (Fin r) F := fun a b => inv a b
  have hZB : A.submatrix ρ γ * Bm = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hR.mul_inv a a.2 b b.2
    rw [Finset.sum_range] at this
    simp only [nat2] at this
    simpa [Fin.ext_iff, hrl a a.2, hcl, ρ, γ, p, q, Bm] using this
  have hsign : ∀ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤˣ) : F) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
  have hdetZ : (A.submatrix ρ γ).det = A.det := by
    have : A.submatrix ρ γ = (A.submatrix ρ id).submatrix id γ := rfl
    rw [this, Matrix.det_permute', Matrix.det_permute, hsign, hsign, one_mul, one_mul]
  have hdetR : (A.submatrix ρ γ).det = det := by
    have hd := hR.det_eq
    simp only at hd
    rw [← hd]
    congr 1
    ext a b
    simp [nat2, hrl a a.2, hcl b b.2, ρ, γ, p, q]
  have hunit : IsUnit (A.submatrix ρ γ).det := by
    have := congrArg Matrix.det hZB
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  refine ⟨hdetZ ▸ hunit, hdetZ.symm.trans hdetR, fun i j => ?_⟩
  have hinvZ : (A.submatrix ρ γ)⁻¹ = Bm := Matrix.inv_eq_right_inv hZB
  rw [Matrix.inv_submatrix_equiv] at hinvZ
  obtain ⟨hci1, hci2⟩ := hci i i.2
  obtain ⟨hri1, hri2⟩ := hri j j.2
  have h1 : γ ⟨ci i, hci1⟩ = i := Fin.ext (by simp [γ, q, hci2])
  have h2 : ρ ⟨ri j, hri1⟩ = j := Fin.ext (by simp [ρ, p, hri2])
  have := congrFun (congrFun hinvZ ⟨ci i, hci1⟩) ⟨ri j, hri1⟩
  rw [Matrix.submatrix_apply, h1, h2] at this
  exact this

theorem border_isUnit_aux {n r k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p q : Fin r → Fin n) (hZ : IsUnit (A.submatrix p q).det)
    (Lc : Matrix (Fin n) (Fin r) F) (hspan : A = Lc * A.submatrix p id)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a, p a ≠ i)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a, q a ≠ j)
    (t : Fin k → F) : IsUnit (border cr cc A t).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  let x : Fin n → F := fun j => v (Fin.castAdd k j)
  let y : Fin k → F := fun a => v (Fin.natAdd n a)
  have hM11 : ∀ i j : Fin n, border cr cc A t (Fin.castAdd k i) (Fin.castAdd k j) = A i j := by
    intro i j; simp [border]
  have hM12 : ∀ (i : Fin n) (a : Fin k),
      border cr cc A t (Fin.castAdd k i) (Fin.natAdd n a) = if i = cr a then 1 else 0 := by
    intro i a; simp [border]
  have hM21 : ∀ (a : Fin k) (j : Fin n),
      border cr cc A t (Fin.natAdd n a) (Fin.castAdd k j) = if j = cc a then 1 else 0 := by
    intro a j; simp [border]
  have hM22 : ∀ a b : Fin k,
      border cr cc A t (Fin.natAdd n a) (Fin.natAdd n b) = if a = b then t a else 0 := by
    intro a b; simp [border, Fin.ext_iff]
  have hrow1 : ∀ i : Fin n, ∑ j, A i j * x j + ∑ a, (if i = cr a then 1 else 0) * y a = 0 := by
    intro i
    have := congrFun hv (Fin.castAdd k i)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at this
    simpa [hM11, hM12] using this
  have hrow2 : ∀ a : Fin k, x (cc a) + t a * y a = 0 := by
    intro a
    have := congrFun hv (Fin.natAdd n a)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at this
    simpa [hM21, hM22] using this
  have hAx_piv : ∀ a, ∑ j, A (p a) j * x j = 0 := by
    intro a
    have := hrow1 (p a)
    have h0 : ∀ b, (if p a = cr b then (1:F) else 0) = 0 :=
      fun b => if_neg (fun h => ((hcrr (p a)).mp ⟨b, h.symm⟩) a rfl)
    simpa [h0] using this
  have hAx : ∀ i, ∑ j, A i j * x j = 0 := by
    intro i
    have hAij : ∀ j, A i j = ∑ a, Lc i a * A (p a) j := fun j => by
      have := congrFun (congrFun hspan i) j
      rw [Matrix.mul_apply] at this
      simpa using this
    calc ∑ j, A i j * x j = ∑ j, ∑ a, Lc i a * (A (p a) j * x j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hAij j, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = ∑ a, Lc i a * ∑ j, A (p a) j * x j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
      _ = 0 := by simp [hAx_piv]
  have hy : ∀ b, y b = 0 := by
    intro b
    have := hrow1 (cr b)
    rw [hAx, zero_add, Finset.sum_eq_single b] at this
    · simpa using this
    · intro c _ hcb; rw [if_neg (fun h => hcb (hcr h).symm), zero_mul]
    · simp
  have hxc : ∀ a, x (cc a) = 0 := by
    intro a; have := hrow2 a; rwa [hy, mul_zero, add_zero] at this
  have hxoff : ∀ j, (∀ a, q a ≠ j) → x j = 0 := fun j hj => by
    obtain ⟨b, rfl⟩ := (hccr j).mpr hj; exact hxc b
  have hq_inj : Function.Injective q := by
    intro b1 b2 hb
    by_contra hne
    apply (isUnit_iff_ne_zero.mp hZ)
    exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hb])
  have hsum : ∀ a, ∑ b, A (p a) (q b) * x (q b) = 0 := by
    intro a
    rw [← hAx_piv a]
    rw [← Finset.sum_image (f := fun j => A (p a) j * x j) (fun b1 _ b2 _ h => hq_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
    rw [hxoff j hj, mul_zero]
  have hxq : ∀ b, x (q b) = 0 := by
    have hZv : (A.submatrix p q) *ᵥ (fun b => x (q b)) = 0 := funext fun a => by
      simp [Matrix.mulVec, dotProduct, hsum]
    have := congrArg (fun w => (A.submatrix p q)⁻¹ *ᵥ w) hZv
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact fun b => congrFun this b
  have hx : ∀ j, x j = 0 := by
    intro j
    by_cases hj : ∃ b, q b = j
    · obtain ⟨b, rfl⟩ := hj; exact hxq b
    · push Not at hj; exact hxoff j hj
  funext w
  refine Fin.addCases (fun j => ?_) (fun a => ?_) w
  · exact hx j
  · exact hy a

theorem rm_border_unit {n N k : ℕ} (A : Matrix (Fin n) (Fin n) F) (hN : n ≤ N)
    (R : RMRes F) (hR : RMValid (nat2 A) N n R) (hk : R.r + k = n)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a < R.r, R.rows a ≠ i.val)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a < R.r, R.cols a ≠ j.val)
    (t : Fin k → F) : IsUnit (border cr cc A t).det := by
  have hrl := rows_lt_of_nat2 A R hR
  let p : Fin R.r → Fin n := fun a => ⟨R.rows a, hrl a a.2⟩
  let q : Fin R.r → Fin n := fun a => ⟨R.cols a, hR.cols_lt a a.2⟩
  let Bm : Matrix (Fin R.r) (Fin R.r) F := fun a b => R.inv a b
  have hZB : A.submatrix p q * Bm = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hR.mul_inv a a.2 b b.2
    rw [Finset.sum_range] at this
    simp only [nat2, p, q, Matrix.submatrix_apply] at this ⊢
    simpa [Fin.ext_iff, hrl a a.2, hR.cols_lt] using this
  have hZ : IsUnit (A.submatrix p q).det := by
    have := congrArg Matrix.det hZB
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  choose coef hcoef using hR.span
  let Lc : Matrix (Fin n) (Fin R.r) F := fun i a => coef i (by omega) a
  have hA : A = Lc * A.submatrix p id := by
    ext i j
    rw [Matrix.mul_apply]
    have := hcoef i (by omega) j j.2
    simp only [nat2, i.2, j.2, and_self, dite_true] at this
    rw [this, Finset.sum_range]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [p, Lc, hrl a a.2]
  refine border_isUnit_aux A p q hZ Lc hA cr cc hcr (fun i => ?_) (fun j => ?_) t
  · rw [hcrr i]
    constructor
    · intro h a hpa; exact h a a.2 (by rw [← hpa])
    · intro h a ha hra; exact h ⟨a, ha⟩ (Fin.ext hra)
  · rw [hccr j]
    constructor
    · intro h a hqa; exact h a a.2 (by rw [← hqa])
    · intro h a ha hca; exact h ⟨a, ha⟩ (Fin.ext hca)

end OPS.ME

namespace OPS
open OddPermSum.Evaluation

theorem rm_leaf_none {F : Type*} [Field F] (A : ℕ → ℕ → F) (c : ℕ) (R : RMRes F)
    (hr : R.r = 0) (hd : R.det = 1) (h : ∀ j < c, A 0 j = 0) : RMValid A 1 c R :=
  OPS.ME.rm_leaf_none A c R hr hd h

theorem rm_leaf_some {F : Type*} [Field F] (A : ℕ → ℕ → F) (c j0 : ℕ) (hj : j0 < c)
    (hx : A 0 j0 ≠ 0) (R : RMRes F) (hr : R.r = 1) (hrow : R.rows 0 = 0) (hcol : R.cols 0 = j0)
    (hinv : R.inv 0 0 = (A 0 j0)⁻¹) (hd : R.det = A 0 j0) : RMValid A 1 c R :=
  OPS.ME.rm_leaf_some A c j0 hj hx R hr hrow hcol hinv hd

theorem rm_merge {F : Type*} [Field F] (P : ℕ → ℕ → F) (h c c' : ℕ) (L : RMRes F)
    (hL : RMValid P h c L) (comp : ℕ → ℕ) (hc' : c' + L.r = c)
    (hcomp_lt : ∀ a < c', comp a < c) (hcomp_ne : ∀ a < c', ∀ b < L.r, comp a ≠ L.cols b)
    (hcomp_inj : ∀ a < c', ∀ b < c', comp a = comp b → a = b)
    (X : ℕ → ℕ → F)
    (hX : ∀ i < h, ∀ j < L.r, X i j = ∑ k ∈ range L.r, P (h + i) (L.cols k) * L.inv k j)
    (S : ℕ → ℕ → F)
    (hS : ∀ i < h, ∀ j < c', S i j = P (h + i) (comp j) - ∑ a ∈ range L.r, X i a * P (L.rows a) (comp j))
    (Rr : RMRes F) (hR : RMValid S h c' Rr)
    (W W2 W3 V : ℕ → ℕ → F)
    (hW : ∀ i < L.r, ∀ j < Rr.r, W i j = ∑ k ∈ range L.r, L.inv i k * P (L.rows k) (comp (Rr.cols j)))
    (hW2 : ∀ i < L.r, ∀ j < Rr.r, W2 i j = ∑ k ∈ range Rr.r, W i k * Rr.inv k j)
    (hW3 : ∀ i < L.r, ∀ j < L.r, W3 i j = ∑ k ∈ range Rr.r, W2 i k * X (Rr.rows k) j)
    (hV : ∀ i < Rr.r, ∀ j < L.r, V i j = ∑ k ∈ range Rr.r, Rr.inv i k * X (Rr.rows k) j)
    (R' : RMRes F) (hr : R'.r = L.r + Rr.r)
    (hrows : ∀ a < R'.r, R'.rows a = if a < L.r then L.rows a else h + Rr.rows (a - L.r))
    (hcols : ∀ a < R'.r, R'.cols a = if a < L.r then L.cols a else comp (Rr.cols (a - L.r)))
    (hinv : ∀ a < R'.r, ∀ b < R'.r, R'.inv a b =
      if a < L.r then (if b < L.r then L.inv a b + W3 a b else - W2 a (b - L.r))
      else (if b < L.r then - V (a - L.r) b else Rr.inv (a - L.r) (b - L.r)))
    (hdet : R'.det = L.det * Rr.det) :
    RMValid P (2 * h) c R' :=
  OPS.ME.rm_merge P h c c' L hL comp hc' hcomp_lt hcomp_ne hcomp_inj X hX S hS Rr hR W W2 W3 V
    hW hW2 hW3 hV R' hr hrows hcols hinv hdet

theorem rm_top_rank {F : Type*} [Field F] {n N : ℕ} (A : Matrix (Fin n) (Fin n) F) (hN : n ≤ N)
    (R : RMRes F) (hR : RMValid (nat2 A) N n R) :
    R.r = A.rank ∧ (∀ a < R.r, R.rows a < n) := OPS.ME.rm_top_rank A hN R hR

theorem rm_top_inverse {F : Type*} [Field F] [CharP F 2] {m N : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (R : RMRes F) (hR : RMValid (nat2 A) N m R) (hr : R.r = m)
    (ri ci : ℕ → ℕ) (hri : ∀ j < m, ri j < m ∧ R.rows (ri j) = j)
    (hci : ∀ i < m, ci i < m ∧ R.cols (ci i) = i) :
    IsUnit A.det ∧ A.det = R.det ∧ ∀ i j : Fin m, A⁻¹ i j = R.inv (ci i) (ri j) :=
  OPS.ME.rm_top_inverse A R hR hr ri ci hri hci

theorem rm_border_unit {F : Type*} [Field F] {n N k : ℕ} (A : Matrix (Fin n) (Fin n) F) (hN : n ≤ N)
    (R : RMRes F) (hR : RMValid (nat2 A) N n R) (hk : R.r + k = n)
    (cr cc : Fin k → Fin n) (hcr : Function.Injective cr)
    (hcrr : ∀ i : Fin n, (∃ b, cr b = i) ↔ ∀ a < R.r, R.rows a ≠ i.val)
    (hccr : ∀ j : Fin n, (∃ b, cc b = j) ↔ ∀ a < R.r, R.cols a ≠ j.val)
    (t : Fin k → F) : IsUnit (border cr cc A t).det :=
  OPS.ME.rm_border_unit A hN R hR hk cr cc hcr hcrr hccr t

end OPS
end


