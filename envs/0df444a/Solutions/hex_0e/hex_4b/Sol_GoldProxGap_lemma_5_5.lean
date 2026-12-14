-- Prove2me | solution 1 for GoldProxGap.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:40:32.413126+00:00
-- url     : https://prove2.me/submissions/e62fa397-5198-4b5b-b890-9bc398795148

import Mathlib
import Definitions.hex_86.hex_14.Def_GoldProxGap_label

open Polynomial

open scoped Classical

open GoldProxGap

set_option linter.unusedSectionVars false

namespace P2M_0e4b7f0f

variable {B : Type} [Field B] [Fintype B] [CharP B 2]

noncomputable def linP {d : ℕ} (c : Fin d → B) : B[X] := ∑ i : Fin d, C (c i) * X ^ (2 ^ (i : ℕ))

lemma mem_dom (D : AddSubgroup B) (x : B) : x ∈ domainFinset D ↔ x ∈ D := by
  simp [domainFinset]

lemma card_dom (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) :
    (domainFinset D).card = 2 ^ d := by
  rw [← hD, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold domainFinset
  congr

lemma natDegree_linP_le {d : ℕ} (c : Fin d → B) : (linP c).natDegree ≤ 2 ^ d / 2 := by
  unfold linP
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have hi := i.isLt
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  calc 2 ^ (i:ℕ) * 2 = 2 ^ ((i:ℕ) + 1) := by ring
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hi

lemma degree_linP_lt {d : ℕ} (c : Fin d → B) : (linP c).degree < ((2 ^ d : ℕ) : WithBot ℕ) := by
  have h := natDegree_linP_le c
  have h2 : 2 ^ d / 2 < 2 ^ d := Nat.div_lt_self (by positivity) (by norm_num)
  calc (linP c).degree ≤ (linP c).natDegree := degree_le_natDegree
    _ < ((2 ^ d : ℕ) : WithBot ℕ) := by exact_mod_cast lt_of_le_of_lt h h2

lemma coeff_linP_pow {d : ℕ} (c : Fin d → B) (i : Fin d) : (linP c).coeff (2 ^ (i:ℕ)) = c i := by
  unfold linP
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg]
    intro h
    exact hji (Fin.ext (Nat.pow_right_injective le_rfl h).symm)
  · simp

lemma coeff_linP_zero {d : ℕ} (c : Fin d → B) : (linP c).coeff 0 = 0 := by
  unfold linP
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  exact (Nat.two_pow_pos _).ne

lemma eval_linP_add {d : ℕ} (c : Fin d → B) (x y : B) :
    (linP c).eval (x + y) = (linP c).eval x + (linP c).eval y := by
  unfold linP
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_pow_char_pow, mul_add]

lemma eval_linP_zero {d : ℕ} (c : Fin d → B) : (linP c).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_linP_zero]

lemma coeff_sq_one (p : B[X]) (hp : p.coeff 0 = 0) : (p ^ 2).coeff 1 = 0 := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 hp
  rw [mul_pow, coeff_X_pow_mul']
  simp

lemma eq_of_agree (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (p q : B[X])
    (hp : p.degree < ((2 ^ d : ℕ) : WithBot ℕ)) (hq : q.degree < ((2 ^ d : ℕ) : WithBot ℕ))
    (h : ∀ x : D, p.eval (x:B) = q.eval (x:B)) : p = q := by
  have hs := card_dom D d hD
  have h1 : p = Lagrange.interpolate (domainFinset D) id (fun x => p.eval x) :=
    Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) (by rw [hs]; exact hp) (fun x _ => rfl)
  have h2 : q = Lagrange.interpolate (domainFinset D) id (fun x => p.eval x) :=
    Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) (by rw [hs]; exact hq)
      (fun x hx => (h ⟨x, (mem_dom D x).1 hx⟩).symm)
  exact h1.trans h2.symm

lemma ellPoly_eval (D : AddSubgroup B) (φ : D →+ ZMod 2) (x : D) :
    (ellPoly D φ).eval (x : B) = ((φ x).val : B) := by
  unfold ellPoly canonicalRep
  have := Lagrange.eval_interpolate_at_node
    (fun x => if h : x ∈ D then ((φ ⟨x, h⟩).val : B) else 0) (Set.injOn_id (domainFinset D : Set B))
    ((mem_dom D x).2 x.2)
  simp only [id] at this
  rw [this, dif_pos x.2]

lemma degree_ellPoly_lt (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (φ : D →+ ZMod 2) :
    (ellPoly D φ).degree < ((2 ^ d : ℕ) : WithBot ℕ) := by
  unfold ellPoly canonicalRep
  rw [← card_dom D d hD]
  exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)

lemma frobRoot_sq (y : B) : (frobRoot B 2 1 y) ^ 2 = y := by
  unfold frobRoot
  have := (iterateFrobeniusEquiv B 2 1).apply_symm_apply y
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
  simp only [pow_one] at this
  exact this

lemma card_hom (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (M : Type) [AddCommGroup M]
    [Module (ZMod 2) M] : Nat.card (D →+ M) = Nat.card M ^ d := by
  let _ : Module (ZMod 2) D := AddCommGroup.zmodModule (fun x => by
    ext; simp [two_nsmul, CharTwo.add_self_eq_zero])
  have hfin : Module.finrank (ZMod 2) D = d := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hD] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  let b := Module.finBasisOfFinrankEq (ZMod 2) D hfin
  let e1 : (D →+ M) ≃ (D →ₗ[ZMod 2] M) :=
    { toFun := fun g => g.toZModLinearMap 2
      invFun := fun l => l.toAddMonoidHom
      left_inv := fun g => by ext; rfl
      right_inv := fun l => by ext; rfl }
  let e2 : (D →ₗ[ZMod 2] M) ≃ (Fin d → M) := (b.constr (ZMod 2)).symm.toEquiv
  rw [Nat.card_congr (e1.trans e2), Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d),
    Fintype.card_fin]

lemma exists_lin (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (g : D →+ B) :
    ∃ c : Fin d → B, ∀ x : D, (linP c).eval (x : B) = g x := by
  let Ψ : (Fin d → B) → (D →+ B) := fun c =>
    { toFun := fun x => (linP c).eval (x : B)
      map_zero' := by simp [eval_linP_zero]
      map_add' := fun x y => by simp [eval_linP_add] }
  have hinj : Function.Injective Ψ := by
    intro c c' h
    have h' : linP c = linP c' := eq_of_agree D d hD _ _ (degree_linP_lt c) (degree_linP_lt c')
      (fun x => by
        have := congrArg (fun F : D →+ B => F x) h
        simpa [Ψ] using this)
    funext i
    rw [← coeff_linP_pow c i, ← coeff_linP_pow c' i, h']
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]; exact CharTwo.add_self_eq_zero x)
  have hcard : Nat.card (D →+ B) = Nat.card (Fin d → B) := by
    rw [card_hom D d hD B, Nat.card_fun]; simp
  have hfin : Finite (D →+ B) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]; exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have hsurj : Function.Surjective Ψ :=
    (Function.Injective.bijective_of_nat_card_le hinj (le_of_eq hcard)).2
  obtain ⟨c, hc⟩ := hsurj g
  exact ⟨c, fun x => by rw [← hc]; rfl⟩

lemma exists_rep (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (φ : D →+ ZMod 2) :
    ∃ c : Fin d → B, ellPoly D φ = linP c := by
  obtain ⟨c, hc⟩ := exists_lin D d hD ((ZMod.castHom (dvd_refl 2) B).toAddMonoidHom.comp φ)
  refine ⟨c, eq_of_agree D d hD _ _ (degree_ellPoly_lt D d hD φ) (degree_linP_lt c) ?_⟩
  intro x
  rw [ellPoly_eval, hc]
  show ((φ x).val : B) = ZMod.castHom (dvd_refl 2) B (φ x)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

lemma lam0_ne_zero (D : AddSubgroup B) : lam0 D ≠ 0 := by
  unfold lam0 locLam locator
  have h0 : (0:B) ∈ domainFinset D := (mem_dom D 0).2 D.zero_mem
  rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase 0 _)]
  simp only [map_zero, sub_zero]
  rw [show (1:ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_ne_zero_iff]
  intro a ha
  exact neg_ne_zero.mpr (Finset.ne_of_mem_erase ha)

lemma locator_monic (D : AddSubgroup B) : (locator (domainFinset D)).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)

lemma locator_natDegree (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) :
    (locator (domainFinset D)).natDegree = 2 ^ d := by
  unfold locator
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
  simp [card_dom D d hD]

lemma locator_dvd (D : AddSubgroup B) (P : B[X]) (hP : ∀ x ∈ D, P.eval x = 0) :
    locator (domainFinset D) ∣ P := by
  unfold locator
  apply Finset.prod_dvd_of_coprime
  · exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _
  · intro x hx
    exact dvd_iff_isRoot.2 (hP x ((mem_dom D x).1 hx))

lemma label_sq (D : AddSubgroup B) (φ : D →+ ZMod 2) : label D φ ^ 2 = (ellPoly D φ).coeff 1 :=
  frobRoot_sq _

lemma val_sq_add (a : ZMod 2) : ((a.val : B)) ^ 2 + (a.val : B) = 0 := by
  have h := ZMod.val_lt a
  interval_cases hv : a.val
  · simp
  · simp [CharTwo.add_self_eq_zero]

lemma key_e (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (φ : D →+ ZMod 2)
    (c : Fin d → B) (hc : ellPoly D φ = linP c) :
    (ellPoly D φ) ^ 2 + ellPoly D φ = C (label D φ ^ 2) * normLocator D := by
  have hvan : ∀ x ∈ D, ((ellPoly D φ) ^ 2 + ellPoly D φ).eval x = 0 := by
    intro x hx
    rw [eval_add, eval_pow, ellPoly_eval D φ ⟨x, hx⟩]
    exact val_sq_add _
  obtain ⟨Q, hQ⟩ := locator_dvd D _ hvan
  have hdeg : ((ellPoly D φ) ^ 2 + ellPoly D φ).natDegree ≤ 2 ^ d := by
    have h1 := natDegree_linP_le c
    rw [← hc] at h1
    have h2 : ((ellPoly D φ) ^ 2).natDegree ≤ 2 * (2 ^ d / 2) :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)
    have h3 : 2 * (2 ^ d / 2) ≤ 2 ^ d := Nat.mul_div_le _ _
    refine (natDegree_add_le _ _).trans (max_le (h2.trans h3) (h1.trans ?_))
    exact Nat.div_le_self _ _
  have hQc : Q = C (Q.coeff 0) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · apply eq_C_of_natDegree_eq_zero
      have := (locator_monic D).natDegree_mul' hQ0
      rw [← hQ, locator_natDegree D d hD] at this
      omega
  have hcoef : ((ellPoly D φ) ^ 2 + ellPoly D φ).coeff 1 = lam0 D * Q.coeff 0 := by
    rw [hQ, hQc, coeff_mul_C]
    rw [coeff_C_zero]
    rfl
  have hl1 : ((ellPoly D φ) ^ 2 + ellPoly D φ).coeff 1 = (ellPoly D φ).coeff 1 := by
    rw [coeff_add, coeff_sq_one _ (by rw [hc]; exact coeff_linP_zero c), zero_add]
  have hq : Q.coeff 0 = label D φ ^ 2 * (lam0 D)⁻¹ := by
    rw [label_sq, ← hl1, hcoef]
    field_simp [lam0_ne_zero D]
  rw [hQ, hQc, hq, normLocator]
  rw [mul_comm (locator (domainFinset D)), ← mul_assoc, ← C_mul]

lemma key_f (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) (φ : D →+ ZMod 2)
    (c : Fin d → B) (hc : ellPoly D φ = linP c) (hω : label D φ ≠ 0) :
    (ellPoly D φ).natDegree = 2 ^ d / 2 ∧ (ellPoly D φ).leadingCoeff = eta D * label D φ := by
  have he := key_e D d hD φ c hc
  have hd : 1 ≤ d := by
    by_contra h
    rw [not_le] at h
    have hd0 : d = 0 := by omega
    subst hd0
    apply hω
    unfold label
    rw [hc]
    simp [linP]
  have hlam := lam0_ne_zero D
  have hR0 : label D φ ^ 2 * (lam0 D)⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero hlam)
  have hReq : C (label D φ ^ 2) * normLocator D =
      C (label D φ ^ 2 * (lam0 D)⁻¹) * locator (domainFinset D) := by
    rw [normLocator, ← mul_assoc, ← C_mul]
  have hRdeg : (C (label D φ ^ 2) * normLocator D).natDegree = 2 ^ d := by
    rw [hReq, natDegree_C_mul hR0, locator_natDegree D d hD]
  have hRlc : (C (label D φ ^ 2) * normLocator D).leadingCoeff = label D φ ^ 2 * (lam0 D)⁻¹ := by
    rw [hReq, leadingCoeff_mul, leadingCoeff_C, (locator_monic D).leadingCoeff, mul_one]
  set ℓ := ellPoly D φ with hℓ
  have hk : 1 ≤ ℓ.natDegree := by
    by_contra h
    rw [not_le] at h
    have h0 : ℓ.natDegree = 0 := by omega
    have : (ℓ ^ 2 + ℓ).natDegree = 0 := by
      rw [eq_C_of_natDegree_eq_zero h0, ← C_pow, ← C_add, natDegree_C]
    rw [he, hRdeg] at this
    exact absurd this (by positivity)
  have hsq : (ℓ ^ 2).natDegree = 2 * ℓ.natDegree := natDegree_pow ℓ 2
  have hlt : ℓ.natDegree < (ℓ ^ 2).natDegree := by omega
  have hdeg : (ℓ ^ 2 + ℓ).natDegree = 2 * ℓ.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hsq]
  have hlc : (ℓ ^ 2 + ℓ).leadingCoeff = ℓ.leadingCoeff ^ 2 := by
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt), leadingCoeff_pow]
  constructor
  · rw [he, hRdeg] at hdeg
    omega
  · rw [he, hRlc] at hlc
    have heta : eta D ^ 2 = (lam0 D)⁻¹ := frobRoot_sq _
    have h2 : (ℓ.leadingCoeff) ^ 2 = (eta D * label D φ) ^ 2 := by
      rw [← hlc, mul_pow, heta]; ring
    exact frobenius_inj B 2 h2

lemma ellPoly_add (D : AddSubgroup B) (φ φ' : D →+ ZMod 2) :
    ellPoly D (φ + φ') = ellPoly D φ + ellPoly D φ' := by
  unfold ellPoly canonicalRep
  rw [← map_add]
  congr 1
  funext x
  simp only [Pi.add_apply]
  split_ifs with h
  · simp only [AddMonoidHom.add_apply]
    rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add (dvd_refl 2)]
  · simp

lemma label_add (D : AddSubgroup B) (φ φ' : D →+ ZMod 2) :
    label D (φ + φ') = label D φ + label D φ' := by
  unfold label
  rw [ellPoly_add, coeff_add, map_add]

lemma val_cast_eq_zero (a : ZMod 2) (h : ((a.val : ℕ) : B) = 0) : a = 0 := by
  have hl := ZMod.val_lt a
  rw [← ZMod.val_eq_zero]
  interval_cases hv : a.val
  · rfl
  · simp at h

lemma label_inj (D : AddSubgroup B) (d : ℕ) (hD : Nat.card D = 2 ^ d) :
    Function.Injective (label D) := by
  intro φ φ' h
  have hadd : label D (φ + φ') = 0 := by rw [label_add, h, CharTwo.add_self_eq_zero]
  obtain ⟨c, hc⟩ := exists_rep D d hD (φ + φ')
  have he := key_e D d hD (φ + φ') c hc
  rw [hadd] at he
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_mul] at he
  have hz : ellPoly D (φ + φ') = 0 := by
    have h2 : ellPoly D (φ + φ') * (ellPoly D (φ + φ') + 1) = 0 := by
      rw [mul_add, mul_one, ← sq]; exact he
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exfalso
      have h4 := congrArg (eval 0) h3
      have h5 := ellPoly_eval D (φ + φ') 0
      simp only [ZeroMemClass.coe_zero, map_zero, ZMod.val_zero, Nat.cast_zero] at h5
      rw [eval_add, eval_one, h5, eval_zero, zero_add] at h4
      exact one_ne_zero h4
  ext x
  have h5 := ellPoly_eval D (φ + φ') x
  rw [hz, eval_zero] at h5
  have h6 := val_cast_eq_zero (B := B) _ h5.symm
  rw [AddMonoidHom.add_apply] at h6
  have h7 : φ x = -(φ' x) := eq_neg_of_add_eq_zero_left h6
  rw [h7, ZMod.neg_eq_self_mod_two]

end P2M_0e4b7f0f

open P2M_0e4b7f0f in
theorem solution {B : Type} [Field B] [Fintype B] [CharP B 2] (D : AddSubgroup B) (d : ℕ)
    (hD : Nat.card D = 2 ^ d) :
    (∀ φ : D →+ ZMod 2,
      (∃ c : Fin d → B, ellPoly D φ = ∑ i : Fin d, C (c i) * X ^ (2 ^ (i : ℕ))) ∧
      (∀ x : D, (ellPoly D φ).eval (x : B) = ((φ x).val : B)) ∧
      (∀ ℓ : B[X], (∃ c : Fin d → B, ℓ = ∑ i : Fin d, C (c i) * X ^ (2 ^ (i : ℕ))) →
        (∀ x : D, ℓ.eval (x : B) = ((φ x).val : B)) → ℓ = ellPoly D φ) ∧
      label D φ ^ 2 = (ellPoly D φ).coeff 1 ∧
      (ellPoly D φ) ^ 2 + ellPoly D φ = C (label D φ ^ 2) * normLocator D ∧
      (label D φ ≠ 0 → (ellPoly D φ).natDegree = 2 ^ d / 2 ∧
        (ellPoly D φ).leadingCoeff = eta D * label D φ)) ∧
    (∃ W : AddSubgroup B, (W : Set B) = labelSpace D ∧ Nat.card W = 2 ^ d) ∧
    Function.Injective (label D) ∧
    (∀ φ φ' : D →+ ZMod 2, label D (φ + φ') = label D φ + label D φ') := by
  refine ⟨?_, ?_, label_inj D d hD, label_add D⟩
  · intro φ
    obtain ⟨c, hc⟩ := exists_rep D d hD φ
    refine ⟨⟨c, hc⟩, ellPoly_eval D φ, ?_, label_sq D φ, key_e D d hD φ c hc,
      key_f D d hD φ c hc⟩
    rintro ℓ ⟨c', rfl⟩ hℓ
    exact eq_of_agree D d hD _ _ (degree_linP_lt c') (degree_ellPoly_lt D d hD φ)
      (fun x => by rw [hℓ x, ellPoly_eval])
  · let labelHom : (D →+ ZMod 2) →+ B := AddMonoidHom.mk' (label D) (label_add D)
    refine ⟨labelHom.range, ?_, ?_⟩
    · rw [AddMonoidHom.coe_range]; rfl
    · have h1 : Nat.card labelHom.range = Nat.card (Set.range labelHom) := by
        rw [← AddMonoidHom.coe_range]; rfl
      rw [h1, Nat.card_range_of_injective (show Function.Injective labelHom from label_inj D d hD),
        card_hom D d hD (ZMod 2)]
      simp

