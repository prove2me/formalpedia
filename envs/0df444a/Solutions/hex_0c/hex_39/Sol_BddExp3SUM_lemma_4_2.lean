-- Prove2me | solution 2 for BddExp3SUM.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:09:47.456319+00:00
-- url     : https://prove2.me/submissions/085b6c4a-5b02-42b9-adc1-de1343e940a7

import Definitions.hex_6f.hex_12.Def_BddExp3SUM_Hash
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open BddExp3SUM

set_option maxHeartbeats 1600000

private theorem row_swap {M r : ℕ} (u v : Grp M r) :
    rowHom u v = rowHom v u := by
  change (∑ i, u i * v i) = ∑ i, v i * u i
  simp only [mul_comm]

private theorem row_basis {M r : ℕ} (j : Fin r) (v : Grp M r) :
    rowHom (Pi.single j 1) v = v j := by
  classical
  change (∑ i, (Pi.single j (1 : ZMod M) : Grp M r) i * v i) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem range_size {M r : ℕ} [NeZero M] (v : Grp M r) :
    Nat.card (rowHom v).range = addOrderOf v := by
  classical
  let A := (rowHom v).range
  change Nat.card A = addOrderOf v
  rw [← IsAddCyclic.exponent_eq_card]
  have hexp (n : ℕ) : AddMonoid.exponent A ∣ n ↔ addOrderOf v ∣ n := by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero]
    constructor
    · intro h
      ext j
      let u : Grp M r := Pi.single j 1
      let z : A := ⟨rowHom v u, ⟨u,rfl⟩⟩
      have hz := congrArg Subtype.val (h z)
      change n • rowHom v u = 0 at hz
      have hrow : rowHom u (n • v) = 0 := by
        rw [map_nsmul, row_swap]
        exact hz
      rw [row_basis] at hrow
      exact hrow
    · intro h a
      obtain ⟨u,hu⟩ := a.property
      apply Subtype.ext
      change n • (a : ZMod M) = 0
      rw [← hu, row_swap, ← map_nsmul, h, map_zero]
  exact Nat.dvd_antisymm ((hexp _).mpr (dvd_refl _)) ((hexp _).mp (dvd_refl _))

private noncomputable def splitHom {A B : Type} [AddGroup A] [AddGroup B]
    (f : A →+ B) (P : B → Prop) :
    {u : A // P (f u)} ≃ ({b : f.range // P b.val} × f.ker) := by
  classical
  let rep (b : f.range) : A := Classical.choose b.property
  have hrep (b : f.range) : f (rep b) = b.val := Classical.choose_spec b.property
  let image (u : A) : f.range := ⟨f u, ⟨u,rfl⟩⟩
  refine
    { toFun := fun u =>
        (⟨image u.val, u.property⟩,
          ⟨u.val - rep (image u.val), by simp [hrep, image]⟩)
      invFun := fun y =>
        ⟨y.2.val + rep y.1.val, by
          rw [map_add, show f y.2.val = 0 from y.2.property, zero_add, hrep]
          exact y.1.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    apply Subtype.ext
    exact sub_add_cancel _ _
  · intro y
    have he : image (y.2.val + rep y.1.val) = y.1.val := by
      apply Subtype.ext
      simp [image,hrep,show f y.2.val = 0 from y.2.property]
    apply Prod.ext
    · exact Subtype.ext he
    · apply Subtype.ext
      change y.2.val + rep y.1.val - rep (image (y.2.val + rep y.1.val)) = y.2.val
      rw [he, add_sub_cancel_right]

private theorem uniform_range {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (P : B → Prop) :
    uniformProb (fun u => P (f u)) =
      (Nat.card {b : f.range // P b.val} : ℝ) / Nat.card f.range := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hCard : Fintype.card A = Fintype.card f.range * Fintype.card f.ker := by
    have hh := Fintype.card_congr (splitHom f (fun _ => True))
    simpa [Fintype.card_prod] using hh
  have hEvent : (Finset.univ.filter fun u : A => P (f u)).card =
      Fintype.card {b : f.range // P b.val} * Fintype.card f.ker := by
    have hh := Fintype.card_congr (splitHom f P)
    rw [Fintype.card_subtype, Fintype.card_prod] at hh
    exact hh
  have hKer : (Fintype.card f.ker : ℝ) ≠ 0 := by positivity
  unfold uniformProb
  have hh : ((Finset.univ.filter fun u : A => P (f u)).card : ℝ) =
      ((Fintype.card {b : f.range // P b.val} : ℝ) * Fintype.card f.ker) := by
    exact_mod_cast hEvent
  rw [hh, hCard, Nat.cast_mul, mul_div_mul_right _ _ hKer]

private theorem row_law {M r : ℕ} [NeZero M] (v : Grp M r) (a : ZMod M) :
    (a ∈ (rowHom v).range →
      uniformProb (fun u : Grp M r => rowHom u v = a) = 1 / (addOrderOf v : ℝ)) ∧
    (a ∉ (rowHom v).range →
      uniformProb (fun u : Grp M r => rowHom u v = a) = 0) := by
  classical
  let f := rowHom v
  simp_rw [row_swap (v:=v)]
  rw [uniform_range f (fun x => x = a)]
  have hsize : Nat.card f.range = addOrderOf v := range_size v
  rw [hsize]
  constructor
  · intro h
    let y : f.range := ⟨a,h⟩
    have hc : Nat.card {b : f.range // b.val = a} = 1 := by
      have he : {b : f.range // b.val = a} ≃ {b : f.range // b = y} :=
        Equiv.subtypeEquivRight (fun b => ⟨fun h => Subtype.ext (show b.val = y.val from h),
          fun h => congrArg Subtype.val h⟩)
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    rw [hc, Nat.cast_one]
  · intro h
    have hc : Nat.card {b : f.range // b.val = a} = 0 := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => h (x.property ▸ x.val.property)⟩
    rw [hc, Nat.cast_zero, zero_div]

private theorem reduction_zero {M p : ℕ} [NeZero M] (hp : p.Prime) (hP : p ∣ M)
    (a : ZMod M) : reduceHom hP a = 0 ↔ p • a = 0 := by
  have hm : p * (M / p) = M := Nat.mul_div_cancel' hP
  have h1 : reduceHom hP a = (a.val : ZMod (M/p)) := by
    rw [← ZMod.natCast_zmod_val a]
    simp [reduceHom]
  have h2 : p • a = (p * a.val : ℕ) := by
    nth_rw 1 [← ZMod.natCast_zmod_val a]
    simp [nsmul_eq_mul]
  rw [h1,h2,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  calc
    (M / p) ∣ a.val ↔ p * (M / p) ∣ p * a.val :=
      (Nat.mul_dvd_mul_iff_left hp.pos).symm
    _ ↔ M ∣ p * a.val := by rw [hm]

private theorem cyclic_torsion {A : Type} [AddGroup A] [Fintype A] [IsAddCyclic A]
    {p : ℕ} (hp : p.Prime) :
    Nat.card {a : A // p • a = 0} = Nat.gcd (Nat.card A) p := by
  classical
  let S := (Finset.univ : Finset A).filter fun a => p • a = 0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change S.card = _
  by_cases hd : p ∣ Nat.card A
  · rw [Nat.gcd_eq_right hd]
    apply le_antisymm
    · exact IsAddCyclic.card_nsmul_eq_zero_le hp.pos
    · have hcard : p ∣ Fintype.card A := by simpa only [Nat.card_eq_fintype_card] using hd
      letI : Fact p.Prime := ⟨hp⟩
      obtain ⟨g,hg⟩ := exists_prime_addOrderOf_dvd_card p hcard
      have hs : (AddSubgroup.zmultiples g : Set A).toFinset ⊆ S := by
        intro a ha
        obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (Set.mem_toFinset.mp ha)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        have h := addOrderOf_nsmul_eq_zero g
        rw [hg] at h
        rw [← natCast_zsmul, smul_comm (p : ℤ) z g, natCast_zsmul, h, smul_zero]
      have hle := Finset.card_le_card hs
      simpa [Fintype.card_zmultiples, hg] using hle
  · have hgcd : Nat.gcd (Nat.card A) p = 1 := by
      refine ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_right _ _)).resolve_right ?_
      intro he
      exact hd (he ▸ Nat.gcd_dvd_left (Nat.card A) p)
    rw [hgcd]
    have hS : S = {0} := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨?_, fun h => by simp [h]⟩
      intro ha
      have h₁ : addOrderOf a ∣ Nat.card A := addOrderOf_dvd_natCard a
      have h₂ : addOrderOf a ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
      have h := Nat.dvd_gcd h₁ h₂
      rw [hgcd, Nat.dvd_one] at h
      simpa [h] using addOrderOf_nsmul_eq_zero a
    simp [hS]

private theorem projected_law {M r p : ℕ} [NeZero M] (hp : p.Prime) (hP : p ∣ M)
    (v : Grp M r) :
    uniformProb (fun u : Grp M r => reduceHom hP (rowHom u v) = 0) =
      (Nat.gcd (addOrderOf v) p : ℝ) / (addOrderOf v : ℝ) := by
  classical
  let f := rowHom v
  simp_rw [row_swap (v:=v)]
  rw [uniform_range f (fun a => reduceHom hP a = 0)]
  rw [show Nat.card f.range = addOrderOf v from range_size v]
  have hc :
      Nat.card {a : f.range // reduceHom hP a.val = 0} =
        Nat.gcd (addOrderOf v) p := by
    have e : {a : f.range // reduceHom hP a.val = 0} ≃
        {a : f.range // p • a = 0} :=
      Equiv.subtypeEquivRight (fun a =>
        (reduction_zero hp hP a.val).trans
          ⟨fun h => Subtype.ext (show (p • a).val = (0 : f.range).val from h),
            fun h => congrArg Subtype.val h⟩)
    rw [Nat.card_congr e, cyclic_torsion hp, show Nat.card f.range = addOrderOf v from range_size v]
  rw [hc]

private theorem uniform_card {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    uniformProb P = (Nat.card {u : Ω // P u} : ℝ) / Nat.card Ω := by
  classical
  unfold uniformProb
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem uniform_rows {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] (P : I → Ω → Prop) :
    uniformProb (fun u : I → Ω => ∀ i, P i (u i)) =
      ∏ i, uniformProb (P i) := by
  classical
  let e : {u : I → Ω // ∀ i, P i (u i)} ≃ ∀ i, {x : Ω // P i x} :=
    { toFun := fun u i => ⟨u.val i, u.property i⟩
      invFun := fun u => ⟨fun i => (u i).val, fun i => (u i).property⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun u => funext fun i => Subtype.ext rfl }
  have hprod : Nat.card (∀ i, {x : Ω // P i x}) = ∏ i, Nat.card {x : Ω // P i x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  have hcard : Nat.card (I → Ω) = (Nat.card Ω) ^ Fintype.card I := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun]
  simp_rw [uniform_card]
  rw [Nat.card_congr e, hprod, hcard, Nat.cast_prod, Nat.cast_pow]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

private theorem quotient_zero {M r e : ℕ} (v : Grp M r) :
    (v : Grp M r ⧸ H M r e) = 0 ↔ v ∈ H M r e := by
  change (v : Grp M r ⧸ H M r e) = ((0 : Grp M r) : Grp M r ⧸ H M r e) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem, sub_zero]

theorem solution {M r k q e p : ℕ} [NeZero M] (_he : e ∈ Dvs M) (hp : p.Prime)
    (_hpe : p ∣ e) (hpM : p ∣ M) :
    (∀ v : Grp M r, ∃ A : AddSubgroup (ZMod M), Nat.card A = addOrderOf v ∧
      ∀ a : ZMod M,
        (a ∈ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 1 / (addOrderOf v : ℝ)) ∧
        (a ∉ A → uniformProb (fun u : Grp M r => rowHom u v = a) = 0)) ∧
    (∀ v ∈ H M r e, v ≠ 0 →
      uniformProb (fun u : Fin (k + q) → Grp M r => KHash e u v = 0) =
        ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ∧
      uniformProb (fun u : Fin (k + q) → Grp M r => piHash hpM e u v = 0) =
        (Nat.gcd (addOrderOf v) p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ∧
      (Nat.gcd (addOrderOf v) p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹ ≤
        (p : ℝ) ^ q * ((addOrderOf v : ℝ) ^ (k + q))⁻¹) ∧
    ∀ v : Grp M r, v ∉ H M r e →
      uniformProb (fun u : Fin (k + q) → Grp M r => KHash e u v = 0) = 0 ∧
      uniformProb (fun u : Fin (k + q) → Grp M r => piHash hpM e u v = 0) = 0 := by
  classical
  refine ⟨fun v => ⟨(rowHom v).range, range_size v, row_law v⟩, ?_, ?_⟩
  · intro v hv _
    have hQ : (v : Grp M r ⧸ H M r e) = 0 := (quotient_zero v).mpr hv
    have hfull := (row_law v 0).1 (AddSubgroup.zero_mem _)
    have hred := projected_law hp hpM v
    have hK (u : Fin (k+q) → Grp M r) :
        KHash e u v = 0 ↔ ∀ i, rowHom (u i) v = 0 := by
      change ((v : Grp M r ⧸ H M r e),fun i => rowHom (u i) v) =
        (0,fun _ => 0) ↔ _
      simp [hQ,funext_iff]
    let P (i : Fin (k+q)) (u : Grp M r) : Prop :=
      Fin.addCases (fun _ : Fin k => rowHom u v = 0)
        (fun _ : Fin q => reduceHom hpM (rowHom u v) = 0) i
    have hPi (u : Fin (k+q) → Grp M r) : piHash hpM e u v = 0 ↔ ∀ i, P i (u i) := by
      change ((v : Grp M r ⧸ H M r e), (fun i : Fin k => rowHom (u (Fin.castAdd q i)) v),
        (fun j : Fin q => reduceHom hpM (rowHom (u (Fin.natAdd k j)) v))) =
        (0, (fun _ => 0), (fun _ => 0)) ↔ _
      simp only [Prod.mk.injEq,hQ,true_and,funext_iff]
      constructor
      · rintro ⟨hu,hr⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [P] using hu j
        · simpa [P] using hr j
      · intro hu
        exact ⟨fun i => by simpa [P] using hu (Fin.castAdd q i),
          fun j => by simpa [P] using hu (Fin.natAdd k j)⟩
    refine ⟨?_,?_,?_⟩
    · simp_rw [hK]
      rw [uniform_rows (fun _ u => rowHom u v = 0)]
      simp only [hfull, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div, inv_pow]
    · simp_rw [hPi]
      rw [uniform_rows P, Fin.prod_univ_add]
      simp only [P,Fin.addCases_left,Fin.addCases_right,hfull,hred,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
      have hn : (addOrderOf v : ℝ) ≠ 0 := by
        exact_mod_cast (addOrderOf_pos v).ne'
      rw [pow_add, div_pow, div_pow, one_pow]
      field_simp [hn] <;> ring
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.gcd_le_right _ hp.pos) _
  · intro v hv
    have hQ : (v : Grp M r ⧸ H M r e) ≠ 0 :=
      fun he => hv ((quotient_zero v).mp he)
    have hK (u : Fin (k+q) → Grp M r) : ¬ KHash e u v = 0 :=
      fun he => hQ (congrArg Prod.fst he)
    have hPi (u : Fin (k+q) → Grp M r) : ¬ piHash hpM e u v = 0 :=
      fun he => hQ (congrArg Prod.fst he)
    simp [uniformProb,hK,hPi]
