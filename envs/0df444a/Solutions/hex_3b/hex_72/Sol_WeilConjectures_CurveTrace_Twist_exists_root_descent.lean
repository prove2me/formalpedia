-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.exists_root_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:57:37.858871+00:00
-- url     : https://prove2.me/submissions/4da03820-d6e7-4db0-a610-d7b7f14f526d

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_cd.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootDescent
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_81.hex_99.Thm_WeilConjectures_CurveTrace_Twist_twistedField_curve
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

section Cyclic

variable {k : Type} {F₀ : Type u} [Field k] [Fintype k] [Field F₀] [Algebra k F₀]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)

include hγk in
theorem _root_.WeilConjectures.CurveTrace.Twist.inv_apply_const (a : k) : γ⁻¹ (algebraMap k F₀ a) = algebraMap k F₀ (a ^ (p ^ m)) := by
  have h := hγk (a ^ (p ^ m))
  have h2 : γ (algebraMap k F₀ (a ^ (p ^ m))) = algebraMap k F₀ a :=
    (iterateFrobenius F₀ p m).injective (by
      rw [iterateFrobenius_def, iterateFrobenius_def, h, map_pow])
  rw [← h2]
  exact γ.symm_apply_apply _

include hγk in
theorem _root_.WeilConjectures.CurveTrace.Twist.invPow_apply_const (i : ℕ) (a : k) :
    (γ⁻¹ ^ i) (algebraMap k F₀ a) = algebraMap k F₀ (a ^ ((p ^ m) ^ i)) := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, RingAut.mul_apply, WeilConjectures.CurveTrace.Twist.inv_apply_const p m γ hγk, ih, ← pow_mul, ← pow_succ']

include hcard hγk hm in
theorem _root_.WeilConjectures.CurveTrace.Twist.le_of_invPow_fixes (i : ℕ) (hi : 0 < i)
    (h : ∀ a : k, (γ⁻¹ ^ i) (algebraMap k F₀ a) = algebraMap k F₀ a) : o ≤ i := by
  have hroot : ∀ a : k, a ^ ((p ^ m) ^ i) = a := fun a =>
    (algebraMap k F₀).injective (by rw [← WeilConjectures.CurveTrace.Twist.invPow_apply_const p m γ hγk, h])
  let P : Polynomial k := Polynomial.X ^ ((p ^ m) ^ i) - Polynomial.X
  have hp1 : 1 < (p ^ m) ^ i :=
    Nat.one_lt_pow hi.ne' (Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt)
  have hdeg : P.natDegree = (p ^ m) ^ i := by
    simp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0] at hdeg; simp at hdeg; omega
  have hsub : (Finset.univ : Finset k).val ⊆ P.roots := by
    intro a _
    rw [Polynomial.mem_roots hP0]
    simp [P, hroot a]
  have hcardle : Fintype.card k ≤ (p ^ m) ^ i := by
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [hdeg] at this
    simpa using this
  rw [hcard] at hcardle
  exact (Nat.pow_le_pow_iff_right (Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt)).mp hcardle

include ho hγo in
theorem _root_.WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma : Finite (Subgroup.zpowers γ) :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨o, ho, hγo⟩).finite_zpowers

include ho hγo hcard hγk hm in
theorem _root_.WeilConjectures.CurveTrace.Twist.adjoin_constants_eq_top :
    haveI := WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma o ho γ hγo
    IntermediateField.adjoin (FixedPoints.subfield (Subgroup.zpowers γ) F₀)
      (Set.range (algebraMap k F₀)) = ⊤ := by
  have := WeilConjectures.CurveTrace.Twist.finite_zpowers_gamma o ho γ hγo
  set S := FixedPoints.subfield (Subgroup.zpowers γ) F₀
  set L := IntermediateField.adjoin S (Set.range (algebraMap k F₀))
  have key : L.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    obtain ⟨g, rfl⟩ := FixedPoints.toAlgAut_surjective (Subgroup.zpowers γ) F₀ σ
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
    have hfix : ∀ a : k, (g : RingAut F₀) (algebraMap k F₀ a) = algebraMap k F₀ a := by
      intro a
      have := hσ ⟨algebraMap k F₀ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
      exact this
    have hinv : γ⁻¹ ^ o = 1 := by rw [inv_pow, hγo, inv_one]
    set N := ((-n) % (o : ℤ)).toNat with hN
    have hNlt : N < o := by
      have h1 := Int.emod_lt_of_pos (-n) (by exact_mod_cast ho : (0 : ℤ) < o)
      have h2 := Int.emod_nonneg (-n) (by exact_mod_cast ho.ne' : (o : ℤ) ≠ 0)
      omega
    have hg : (g : RingAut F₀) = γ⁻¹ ^ N := by
      have hneg : γ ^ n = γ⁻¹ ^ (-n) := by rw [inv_zpow', neg_neg]
      rw [← hn, hneg, zpow_eq_zpow_emod' (-n) hinv, ← zpow_natCast]
      congr 1
      have h2 := Int.emod_nonneg (-n) (by exact_mod_cast ho.ne' : (o : ℤ) ≠ 0)
      omega
    have hN0 : N = 0 := by
      by_contra hne
      have := WeilConjectures.CurveTrace.Twist.le_of_invPow_fixes p m o hcard hm γ hγk N (Nat.pos_of_ne_zero hne)
        (fun a => by rw [← hg]; exact hfix a)
      omega
    have hg1 : g = 1 := Subtype.ext (by rw [hg, hN0, pow_zero]; rfl)
    rw [hg1, map_one]
    exact Subgroup.one_mem _
  rw [← IsGalois.fixedField_fixingSubgroup L, key, IntermediateField.fixedField_bot]

variable [CharP k p]

section Card

open Polynomial

variable (k)

omit [Fintype k] in
theorem _root_.WeilConjectures.CurveTrace.Twist.dvd_X_pow_pow_sub_X (j : ℕ) :
    (X ^ (p ^ m) - X : k[X]) ∣ X ^ ((p ^ m) ^ j) - X := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (X ^ ((p ^ m) ^ (j + 1)) - X : k[X]) =
        (X ^ ((p ^ m) ^ j) - X) ^ (p ^ m) + (X ^ (p ^ m) - X) := by
      have e : (X ^ ((p ^ m) ^ j) : k[X]) ^ (p ^ m) = X ^ ((p ^ m) ^ (j + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [sub_pow_char_pow, e]
      ring
    rw [h]
    exact dvd_add (dvd_pow ih (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) dvd_rfl

include ho hm hcard in
theorem _root_.WeilConjectures.CurveTrace.Twist.card_small :
    Nat.card {x : k // x ^ (p ^ m) = x} = p ^ m := by
  classical
  set q := p ^ m
  have hq1 : 1 < q := Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt
  let P : k[X] := X ^ q - X
  have hdegP : P.natDegree = q := by
    simp only [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq1]
  have hP0 : P ≠ 0 := by intro h; rw [h] at hdegP; simp at hdegP; omega
  have hQ0 : (X ^ Fintype.card k - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k
    (by rw [hcard]; exact Nat.one_lt_pow ho.ne' hq1)
  have hsplitQ : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    rfl
  have hdvd : P ∣ X ^ Fintype.card k - X := by rw [hcard]; exact WeilConjectures.CurveTrace.Twist.dvd_X_pow_pow_sub_X k p m o
  have hsplit : P.Splits := hsplitQ.of_dvd hQ0 hdvd
  have hroots : P.roots.card = q := by rw [splits_iff_card_roots.1 hsplit, hdegP]
  have hsep : P.Separable := galois_poly_separable p q (dvd_pow_self p hm.ne')
  have hnodup : P.roots.Nodup := nodup_roots hsep
  have hmem : ∀ x : k, x ∈ P.roots ↔ x ^ q = x := by
    intro x
    rw [mem_roots hP0]
    simp [P, sub_eq_zero]
  calc Nat.card {x : k // x ^ q = x}
      = Nat.card {x : k // x ∈ P.roots.toFinset} := by
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
          rw [Multiset.mem_toFinset, hmem]))
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = q := by rw [Multiset.toFinset_card_of_nodup hnodup, hroots]

end Card

include hcard ho hm in

theorem _root_.WeilConjectures.CurveTrace.Twist.smallConstants_card : Nat.card (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) = p ^ m := by
  rw [← WeilConjectures.CurveTrace.Twist.card_small k p m o ho hcard hm]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
    simp only [WeilConjectures.CurveTrace.Twist.smallConstants, RingHom.mem_eqLocusField, RingHom.id_apply, iterateFrobenius_def]
    exact eq_comm))

end Cyclic

section Root

variable {k : Type} {K : Type*} {F₀ F : Type u} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] [IsCurveOver k F₀] [IsCurveOver K F]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] [CharP k p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (ψ : F →ₐ[K] F) (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = algebraMap F₀ F ((γ x) ^ (p ^ m)))

include ho hcard hm hγo hγk hfg hgen hψ in
theorem _root_.solution :
    ∃ (E : Type) (_ : Field E) (_ : Finite E), Nat.card E = p ^ m ∧
      ∃ (F₁ : Type u) (_ : Field F₁) (_ : Algebra E F₁) (_ : Algebra F₁ F)
        (_ : IsCurveOver E F₁),
        (∃ s : Finset F₁, adjoin E (s : Set F₁) = ⊤) ∧
        adjoin K (Set.range (algebraMap F₁ F)) = ⊤ ∧
        ∀ x : F₁, ψ (algebraMap F₁ F x) = algebraMap F₁ F (x ^ Nat.card E) := by
  letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
  obtain ⟨hcurve, hfg₁⟩ := WeilConjectures.CurveTrace.Twist.twistedField_curve p m o ho hcard hm γ hγo hγk hfg
  have hE := WeilConjectures.CurveTrace.Twist.smallConstants_card p m o ho hcard hm (k := k)
  letI : Algebra (WeilConjectures.CurveTrace.Twist.twistedField γ) F :=
    ((algebraMap F₀ F).comp (WeilConjectures.CurveTrace.Twist.twistedField γ).subtype).toAlgebra
  refine ⟨WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k), inferInstance, inferInstance, hE,
    WeilConjectures.CurveTrace.Twist.twistedField γ, inferInstance, inferInstance, inferInstance, hcurve, hfg₁, ?_, ?_⟩
  · -- `k` et `F₁` engendrent `F₀`, donc `K` et `F₁` engendrent `F`
    have htop := WeilConjectures.CurveTrace.Twist.adjoin_constants_eq_top p m o ho hcard hm γ hγo hγk
    apply top_unique
    rw [← hgen]
    apply adjoin_le_iff.2
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ IntermediateField.adjoin (WeilConjectures.CurveTrace.Twist.twistedField γ) (Set.range (algebraMap k F₀)) := by
      rw [htop]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k K F]
      exact IntermediateField.algebraMap_mem _ _
    | algebraMap s =>
      exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · intro x
    change ψ (algebraMap F₀ F x) = algebraMap F₀ F ((x : F₀) ^ Nat.card _)
    rw [hψ, hE]
    congr 2
    exact x.2 ⟨γ, Subgroup.mem_zpowers γ⟩

end Root

end WeilConjectures.CurveTrace.Twist

end

end
