-- Prove2me | solution 1 for SymCircMM.lemma_C_1_product_bidegree
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:06:20.380725+00:00
-- url     : https://prove2.me/submissions/656a8600-ed04-4471-98d7-d5e2cd317267

import Mathlib
import Definitions.hex_32.hex_88.Def_SymCircMM_MMVar

section
set_option autoImplicit false

namespace SymCircMM
namespace Dev
namespace C1

open MvPolynomial

noncomputable abbrev cmp {ι F : Type} [Field F] (d : ℕ × ℕ) (p : MvPolynomial (MMVar ι) F) :
    MvPolynomial (MMVar ι) F :=
  MvPolynomial.weightedHomogeneousComponent bideg d p

def adg (d : ℕ × ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (d.1 + 1) ×ˢ Finset.range (d.2 + 1)) ×ˢ
    (Finset.range (d.1 + 1) ×ˢ Finset.range (d.2 + 1))).filter (fun x => x.1 + x.2 = d)

lemma mem_adg {d : ℕ × ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} : x ∈ adg d ↔ x.1 + x.2 = d := by
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  obtain ⟨d1, d2⟩ := d
  simp only [adg, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk_add_mk,
    Prod.mk.injEq]
  omega

lemma cmp_monomial {ι F : Type} [Field F] (x : ℕ × ℕ) (s : MMVar ι →₀ ℕ) (a : F) :
    cmp x (monomial s a) = if x = Finsupp.weight bideg s then monomial s a else 0 := by
  classical
  apply weightedHomogeneousComponent_of_mem
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).2
    (isWeightedHomogeneous_monomial _ _ _ rfl)

lemma cmp_add {ι F : Type} [Field F] (d : ℕ × ℕ) (p q : MvPolynomial (MMVar ι) F) :
    cmp d (p + q) = cmp d p + cmp d q := map_add _ _ _

lemma cmp_one {ι F : Type} [Field F] (x : ℕ × ℕ) (hx : x ≠ (0, 0)) :
    cmp x (1 : MvPolynomial (MMVar ι) F) = 0 := by
  have : (1 : MvPolynomial (MMVar ι) F) = monomial 0 1 := by rw [← C_apply, map_one]
  rw [this, cmp_monomial, if_neg]
  rw [map_zero]; exact hx

lemma cmp_mul {ι F : Type} [Field F] (p q : MvPolynomial (MMVar ι) F) (d : ℕ × ℕ) :
    cmp d (p * q) = ∑ x ∈ adg d, cmp x.1 p * cmp x.2 q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | monomial t b =>
      rw [monomial_mul]
      simp only [cmp_monomial, map_add]
      by_cases h : Finsupp.weight bideg s + Finsupp.weight bideg t = d
      · rw [if_pos h.symm, Finset.sum_eq_single_of_mem (Finsupp.weight bideg s, Finsupp.weight bideg t)]
        · simp [monomial_mul]
        · rw [mem_adg]; exact h
        · intro x hx hne
          rw [mem_adg] at hx
          have : ¬ (x.1 = Finsupp.weight bideg s ∧ x.2 = Finsupp.weight bideg t) := by
            rintro ⟨h1, h2⟩; apply hne; exact Prod.ext h1 h2
          by_cases h1 : x.1 = Finsupp.weight bideg s
          · have h2 : x.2 ≠ Finsupp.weight bideg t := fun h2 => this ⟨h1, h2⟩
            simp [h2]
          · simp [h1]
      · rw [if_neg (fun h' => h h'.symm), Finset.sum_eq_zero]
        intro x hx
        rw [mem_adg] at hx
        by_cases h1 : x.1 = Finsupp.weight bideg s
        · by_cases h2 : x.2 = Finsupp.weight bideg t
          · exfalso; apply h; rw [← hx, h1, h2]
          · simp [h2]
        · simp [h1]
    | add q1 q2 h1 h2 =>
      rw [mul_add, cmp_add, h1, h2, ← Finset.sum_add_distrib]
      simp [mul_add]
  | add p1 p2 h1 h2 =>
    rw [add_mul, cmp_add, h1, h2, ← Finset.sum_add_distrib]
    simp [add_mul]

lemma ad00 : adg ((0, 0) : ℕ × ℕ) = {((0, 0), (0, 0))} := by
  ext x; simp only [mem_adg, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega
lemma ad10 : adg ((1, 0) : ℕ × ℕ) = {((0, 0), (1, 0)), ((1, 0), (0, 0))} := by
  ext x; simp only [mem_adg, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega
lemma ad01 : adg ((0, 1) : ℕ × ℕ) = {((0, 0), (0, 1)), ((0, 1), (0, 0))} := by
  ext x; simp only [mem_adg, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega
lemma ad11 : adg ((1, 1) : ℕ × ℕ) =
    {((0, 0), (1, 1)), ((0, 1), (1, 0)), ((1, 0), (0, 1)), ((1, 1), (0, 0))} := by
  ext x; simp only [mem_adg, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := x
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

lemma cmp00 {ι F : Type} [Field F] (p : MvPolynomial (MMVar ι) F) :
    cmp (0, 0) p = C (coeff 0 p) := by
  have : ∀ v : MMVar ι, bideg v ≠ 0 := by
    intro v; cases v <;> simp [bideg]
  exact weightedHomogeneousComponent_zero p this

lemma cmp_mul00 {ι F : Type} [Field F] (p q : MvPolynomial (MMVar ι) F) :
    cmp (0, 0) (p * q) = cmp (0, 0) p * cmp (0, 0) q := by
  rw [cmp_mul, ad00]; simp

lemma cmp_mul10 {ι F : Type} [Field F] (p q : MvPolynomial (MMVar ι) F) :
    cmp (1, 0) (p * q) = cmp (0, 0) p * cmp (1, 0) q + cmp (1, 0) p * cmp (0, 0) q := by
  rw [cmp_mul, ad10]; simp

lemma cmp_mul01 {ι F : Type} [Field F] (p q : MvPolynomial (MMVar ι) F) :
    cmp (0, 1) (p * q) = cmp (0, 0) p * cmp (0, 1) q + cmp (0, 1) p * cmp (0, 0) q := by
  rw [cmp_mul, ad01]; simp

lemma cmp_mul11 {ι F : Type} [Field F] (p q : MvPolynomial (MMVar ι) F) :
    cmp (1, 1) (p * q) = cmp (0, 0) p * cmp (1, 1) q + cmp (0, 1) p * cmp (1, 0) q +
      cmp (1, 0) p * cmp (0, 1) q + cmp (1, 1) p * cmp (0, 0) q := by
  rw [cmp_mul, ad11]
  simp [add_assoc]

section prod

variable {ι F κ : Type} [Field F] [DecidableEq κ] (u : κ → MvPolynomial (MMVar ι) F)

lemma prod_cmp (s : Finset κ) :
    cmp (0, 0) (∏ i ∈ s, u i) = C (∏ i ∈ s, coeff 0 (u i)) ∧
    cmp (1, 0) (∏ i ∈ s, u i) =
      ∑ i ∈ s, C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (1, 0) (u i) ∧
    cmp (0, 1) (∏ i ∈ s, u i) =
      ∑ i ∈ s, C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (0, 1) (u i) ∧
    cmp (1, 1) (∏ i ∈ s, u i) =
      ∑ i ∈ s, C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (1, 1) (u i) +
      ∑ i ∈ s, ∑ i' ∈ s.erase i,
        C (∏ j ∈ (s.erase i).erase i', coeff 0 (u j)) * cmp (1, 0) (u i) * cmp (0, 1) (u i') := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : cmp (0, 0) (1 : MvPolynomial (MMVar ι) F) = 1 := by
      rw [cmp00]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simp [cmp_one]
    · simp [cmp_one]
    · simp [cmp_one]
  | insert a s ha ih =>
    obtain ⟨h00, h10, h01, h11⟩ := ih
    have e1 : ∀ i ∈ s, (insert a s).erase i = insert a (s.erase i) := fun i hi =>
      Finset.erase_insert_of_ne (fun h => ha (h ▸ hi))
    have na : ∀ i ∈ s, a ∉ s.erase i := fun i _ h => ha (Finset.mem_of_mem_erase h)
    have key : ∀ i ∈ s, (C (∏ j ∈ (insert a s).erase i, coeff 0 (u j)) : MvPolynomial (MMVar ι) F) =
        (C (coeff 0 (u a)) * C (∏ j ∈ s.erase i, coeff 0 (u j)) : MvPolynomial (MMVar ι) F) := by
      intro i hi
      rw [e1 i hi, Finset.prod_insert (na i hi), map_mul]
    have hsD : ∀ d : ℕ × ℕ, ∑ i ∈ s, C (∏ j ∈ (insert a s).erase i, coeff 0 (u j)) * cmp d (u i) =
        ∑ i ∈ s, C (coeff 0 (u a)) * (C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp d (u i)) :=
      fun d => Finset.sum_congr rfl (fun i hi => by rw [key i hi, mul_assoc])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, cmp_mul00, h00, cmp00, Finset.prod_insert ha, map_mul]
    · rw [Finset.prod_insert ha, cmp_mul10, h00, h10, cmp00, Finset.sum_insert ha,
        Finset.erase_insert ha, hsD, Finset.mul_sum]
      ring
    · rw [Finset.prod_insert ha, cmp_mul01, h00, h01, cmp00, Finset.sum_insert ha,
        Finset.erase_insert ha, hsD, Finset.mul_sum]
      ring
    · have inner : ∀ i ∈ s, ∑ i' ∈ (insert a s).erase i,
          C (∏ j ∈ ((insert a s).erase i).erase i', coeff 0 (u j)) * cmp (1, 0) (u i) *
            cmp (0, 1) (u i') =
          C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (1, 0) (u i) * cmp (0, 1) (u a) +
          ∑ i' ∈ s.erase i, C (coeff 0 (u a)) *
            (C (∏ j ∈ (s.erase i).erase i', coeff 0 (u j)) * cmp (1, 0) (u i) *
              cmp (0, 1) (u i')) := by
        intro i hi
        rw [e1 i hi, Finset.sum_insert (na i hi), Finset.erase_insert (na i hi)]
        congr 1
        refine Finset.sum_congr rfl (fun i' hi' => ?_)
        have hne : a ≠ i' := fun h => na i hi (h ▸ hi')
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert]
        · rw [map_mul]; ring
        · intro h; exact na i hi (Finset.mem_of_mem_erase h)
      have inner_a : ∑ i' ∈ (insert a s).erase a,
          C (∏ j ∈ ((insert a s).erase a).erase i', coeff 0 (u j)) * cmp (1, 0) (u a) *
            cmp (0, 1) (u i') =
          ∑ i' ∈ s, C (∏ j ∈ s.erase i', coeff 0 (u j)) * cmp (1, 0) (u a) *
            cmp (0, 1) (u i') := by
        rw [Finset.erase_insert ha]
      rw [Finset.prod_insert ha, cmp_mul11, h00, h10, h01, h11, cmp00,
        Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha,
        hsD, Finset.sum_congr rfl inner]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      have g1 : ∑ i ∈ s, cmp (0, 1) (u a) * (C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (1, 0) (u i)) =
          ∑ x ∈ s, C (∏ j ∈ s.erase x, coeff 0 (u j)) * cmp (1, 0) (u x) * cmp (0, 1) (u a) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      have g2 : ∑ i ∈ s, cmp (1, 0) (u a) * (C (∏ j ∈ s.erase i, coeff 0 (u j)) * cmp (0, 1) (u i)) =
          ∑ i' ∈ s, C (∏ j ∈ s.erase i', coeff 0 (u j)) * cmp (1, 0) (u a) * cmp (0, 1) (u i') :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [g1, g2]
      ring

end prod

section rename

variable {ι F : Type} [Field F]

lemma weight_mapDomain (e : Equiv.Perm (MMVar ι)) (he : ∀ v, bideg (e v) = bideg v)
    (y : MMVar ι →₀ ℕ) :
    Finsupp.weight bideg (Finsupp.mapDomain e y) = Finsupp.weight bideg y := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index_inj e.injective]
  simp [he]

lemma rename_cmp (e : Equiv.Perm (MMVar ι)) (he : ∀ v, bideg (e v) = bideg v) (d : ℕ × ℕ)
    (p : MvPolynomial (MMVar ι) F) :
    rename e (cmp d p) = cmp d (rename e p) := by
  classical
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, Finsupp.mapDomain e y = x :=
    ⟨Finsupp.mapDomain e.symm x, by
      rw [← Finsupp.mapDomain_comp]; simp⟩
  rw [coeff_rename_mapDomain e e.injective, coeff_weightedHomogeneousComponent,
    coeff_weightedHomogeneousComponent, weight_mapDomain e he,
    coeff_rename_mapDomain e e.injective]

lemma coeff0_rename (e : Equiv.Perm (MMVar ι)) (p : MvPolynomial (MMVar ι) F) :
    coeff 0 (rename e p) = coeff 0 p := by
  simpa using coeff_rename_mapDomain e e.injective p 0

lemma bideg_mmAct (σ : Equiv.Perm ι) (v : MMVar ι) : bideg (mmAct σ v) = bideg v := by
  rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [mmAct, bideg]

end rename

end C1
end Dev

open Dev.C1 in
theorem chk_lemma_C_1_product_bidegree {ι F : Type} [Fintype ι] [Field F] {m : ℕ}
    (u : Fin m → MvPolynomial (MMVar ι) F) :
    let comp : ℕ × ℕ → MvPolynomial (MMVar ι) F → MvPolynomial (MMVar ι) F :=
      fun d p => MvPolynomial.weightedHomogeneousComponent bideg d p
    let c : Fin m → F := fun i => MvPolynomial.coeff 0 (u i)
    let L : Fin m → MvPolynomial (MMVar ι) F := fun i => comp (1, 0) (u i)
    let M : Fin m → MvPolynomial (MMVar ι) F := fun i => comp (0, 1) (u i)
    let off : MvPolynomial (MMVar ι) F := ∑ i, ∑ i' ∈ Finset.univ.erase i,
      MvPolynomial.C (∏ j ∈ (Finset.univ.erase i).erase i', c j) * L i * M i'
    let SL : MvPolynomial (MMVar ι) F := ∑ i, MvPolynomial.C (c i)⁻¹ * L i
    let SM : MvPolynomial (MMVar ι) F := ∑ i, MvPolynomial.C (c i)⁻¹ * M i
    (comp (1, 1) (∏ i, u i) =
        ∑ i, MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * comp (1, 1) (u i) + off) ∧
    ((∀ i, c i ≠ 0) → off = MvPolynomial.C (∏ j, c j) * (SL * SM) -
        MvPolynomial.C (∏ j, c j) * ∑ i, MvPolynomial.C (c i ^ 2)⁻¹ * (L i * M i)) ∧
    (∃ t ≤ m + 1, ∃ L' M' : Fin t → MvPolynomial (MMVar ι) F,
        (∀ s, MvPolynomial.IsWeightedHomogeneous bideg (L' s) (1, 0)) ∧
        (∀ s, MvPolynomial.IsWeightedHomogeneous bideg (M' s) (0, 1)) ∧
        off = ∑ s, L' s * M' s) ∧
    (∀ (σ : Equiv.Perm ι) (π : Equiv.Perm (Fin m)),
        (∀ i, MvPolynomial.rename (mmAct σ) (u i) = u (π i)) →
        MvPolynomial.rename (mmAct σ) (SL * SM) = SL * SM ∧
        ∀ i, MvPolynomial.rename (mmAct σ) (L i * M i) = L (π i) * M (π i)) := by
  intro comp c L M off SL SM
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (prod_cmp u Finset.univ).2.2.2
  · intro hc
    have hE : ∀ i i', i' ∈ Finset.univ.erase i →
        (MvPolynomial.C (∏ j ∈ (Finset.univ.erase i).erase i', c j) * L i * M i' :
          MvPolynomial (MMVar ι) F) =
        MvPolynomial.C (∏ j, c j) * ((MvPolynomial.C (c i)⁻¹ * L i) *
          (MvPolynomial.C (c i')⁻¹ * M i')) := by
      intro i i' hi'
      have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
      have h1 : c i * ∏ j ∈ Finset.univ.erase i, c j = ∏ j, c j :=
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : c i' * ∏ j ∈ (Finset.univ.erase i).erase i', c j = ∏ j ∈ Finset.univ.erase i, c j :=
        Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      have h3 : ∏ j ∈ (Finset.univ.erase i).erase i', c j = (∏ j, c j) * (c i)⁻¹ * (c i')⁻¹ := by
        have := hc i; have := hc i'
        rw [← h1, ← h2]; field_simp
      rw [h3, map_mul, map_mul]; ring
    have hSS : SL * SM = ∑ i, MvPolynomial.C (c i ^ 2)⁻¹ * (L i * M i) +
        ∑ i, ∑ i' ∈ Finset.univ.erase i, ((MvPolynomial.C (c i)⁻¹ * L i) *
          (MvPolynomial.C (c i')⁻¹ * M i')) := by
      show (∑ i, MvPolynomial.C (c i)⁻¹ * L i) * (∑ i, MvPolynomial.C (c i)⁻¹ * M i) = _
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have : (MvPolynomial.C (c i ^ 2)⁻¹ : MvPolynomial (MMVar ι) F) =
          MvPolynomial.C (c i)⁻¹ * MvPolynomial.C (c i)⁻¹ := by
        rw [← map_mul]; congr 1; rw [sq, mul_inv]
      rw [this]; ring
    rw [hSS, mul_add, add_sub_cancel_left, Finset.mul_sum]
    show ∑ i, ∑ i' ∈ Finset.univ.erase i,
      MvPolynomial.C (∏ j ∈ (Finset.univ.erase i).erase i', c j) * L i * M i' = _
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i' hi' => hE i i' hi')
  · refine ⟨m, Nat.le_succ m, fun i => L i, fun i => ∑ i' ∈ Finset.univ.erase i,
      MvPolynomial.C (∏ j ∈ (Finset.univ.erase i).erase i', c j) * M i', ?_, ?_, ?_⟩
    · intro i
      exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · intro i
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun i' _ => ?_)
      exact MvPolynomial.IsWeightedHomogeneous.C_mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _) _
    · show ∑ i, ∑ i' ∈ Finset.univ.erase i,
        MvPolynomial.C (∏ j ∈ (Finset.univ.erase i).erase i', c j) * L i * M i' = _
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i' _ => by ring)
  · intro σ π h
    have he := bideg_mmAct σ
    have hL : ∀ i, MvPolynomial.rename (mmAct σ) (L i) = L (π i) := by
      intro i
      show MvPolynomial.rename (mmAct σ) (cmp (1, 0) (u i)) = cmp (1, 0) (u (π i))
      rw [rename_cmp _ he, h]
    have hM : ∀ i, MvPolynomial.rename (mmAct σ) (M i) = M (π i) := by
      intro i
      show MvPolynomial.rename (mmAct σ) (cmp (0, 1) (u i)) = cmp (0, 1) (u (π i))
      rw [rename_cmp _ he, h]
    have hc : ∀ i, c (π i) = c i := by
      intro i
      show MvPolynomial.coeff 0 (u (π i)) = MvPolynomial.coeff 0 (u i)
      rw [← h, coeff0_rename]
    have hSL : MvPolynomial.rename (mmAct σ) SL = SL := by
      show MvPolynomial.rename (mmAct σ) (∑ i, MvPolynomial.C (c i)⁻¹ * L i) =
        ∑ i, MvPolynomial.C (c i)⁻¹ * L i
      rw [map_sum]
      simp only [map_mul, MvPolynomial.rename_C, hL]
      rw [← Equiv.sum_comp π (fun j => MvPolynomial.C (c j)⁻¹ * L j)]
      simp [hc]
    have hSM : MvPolynomial.rename (mmAct σ) SM = SM := by
      show MvPolynomial.rename (mmAct σ) (∑ i, MvPolynomial.C (c i)⁻¹ * M i) =
        ∑ i, MvPolynomial.C (c i)⁻¹ * M i
      rw [map_sum]
      simp only [map_mul, MvPolynomial.rename_C, hM]
      rw [← Equiv.sum_comp π (fun j => MvPolynomial.C (c j)⁻¹ * M j)]
      simp [hc]
    refine ⟨?_, ?_⟩
    · rw [map_mul, hSL, hSM]
    · intro i
      rw [map_mul, hL, hM]

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_lemma_C_1_product_bidegree := @SymCircMM.chk_lemma_C_1_product_bidegree
