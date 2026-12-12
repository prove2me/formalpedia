-- Prove2me | Definitions.hex_94.hex_1e.Def_HeilGiraudinAuxiliaryWeights
-- name    : HeilGiraudinAuxiliaryWeights
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:40:00.79745+00:00
-- url     : https://prove2.me/theorems/941e25b2-4d97-5368-8f83-96fb8b749ae7
-- title:
--   Heilbronn Giraudin module GiraudinAuxiliaryWeights
-- statement:
--   Module `GiraudinAuxiliaryWeights` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinAuxiliaryWeights.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Mathlib

/-! Affine action and inclusion weights, ported from the local OpenAI reference. -/

/-! `OAI.Geometry.HeilbronnTriangle.UniformAction`. -/

namespace OAI

namespace Problem355.UniformAction

open scoped BigOperators

section Action

variable {G X : Type*} [Group G] [Fintype G] [finiteAction : Fintype X] [DecidableEq X]
  [MulAction G X] [MulAction.IsPretransitive G X]

theorem transporter_card_eq {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] (x y z : X) :
    Fintype.card {g : G // g • x = y} =
      Fintype.card {g : G // g • x = z} := by
  classical
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y z
  apply Fintype.card_congr
  exact
    { toFun := fun g => ⟨h * g.1, by rw [mul_smul, g.2, hh]⟩
      invFun := fun g => ⟨h⁻¹ * g.1, by
        rw [mul_smul, g.2, ← hh, inv_smul_smul]⟩
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }

theorem card_smul_mem (x : X) (S : Finset X) :
    (Finset.univ.filter (fun g : G => g • x ∈ S)).card * Fintype.card X =
      Fintype.card G * S.card := by
  classical
  let c := (Finset.univ.filter (fun g : G => g • x = x)).card
  have hc (y : X) :
      (Finset.univ.filter (fun g : G => g • x = y)).card = c := by
    simpa only [Fintype.card_subtype] using transporter_card_eq (G := G) x y x
  have hs := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) S (fun g => g • x)
  simp_rw [hc] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  have ht := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) (Finset.univ : Finset X) (fun g => g • x)
  simp_rw [hc] at ht
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Finset.mem_univ, Finset.filter_true] at ht
  rw [← hs, ← ht]
  ring

theorem smul_probability (x : X) (S : Finset X) :
    ((Finset.univ.filter (fun g : G => g • x ∈ S)).card : ℝ) /
        Fintype.card G = (S.card : ℝ) / Fintype.card X := by
  classical
  let : Nonempty X := ⟨x⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hX : (Fintype.card X : ℝ) ≠ 0 := by positivity
  apply (div_eq_div_iff hG hX).2
  exact_mod_cast (card_smul_mem (G := G) x S).trans (Nat.mul_comm _ _)

end Action

section Conditioning

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem conditional_density_le (A E : Finset Ω) (hA : A.Nonempty)
    (K : ℝ) (hsize : (Fintype.card Ω : ℝ) ≤ K * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      K * ((E.card : ℝ) / Fintype.card Ω) := by
  let : Nonempty Ω := ⟨hA.choose⟩
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hNp : (0 : ℝ) < Fintype.card Ω := by positivity
  have hi : ((A ∩ E).card : ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : A ∩ E ⊆ E)
  have h1 := mul_le_mul_of_nonneg_right hi hNp.le
  have h2 := mul_le_mul_of_nonneg_left hsize (show (0 : ℝ) ≤ E.card by positivity)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hAp hNp).2
  nlinarith

theorem conditional_density_le_two (A E : Finset Ω) (hA : A.Nonempty)
    (hsize : Fintype.card Ω ≤ 2 * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      2 * ((E.card : ℝ) / Fintype.card Ω) := by
  apply conditional_density_le A E hA 2
  exact_mod_cast hsize

end Conditioning

variable {G X : Type*} [Group G] [Fintype G] [Fintype X]
  [DecidableEq G] [DecidableEq X] [MulAction G X]
  [MulAction.IsPretransitive G X]

theorem restricted_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have h := conditional_density_le_two A
    (Finset.univ.filter (fun g : G => g • x ∈ S)) hA hsize
  simpa only [Finset.inter_filter, Finset.inter_univ, smul_probability] using h

open scoped Pointwise in

theorem restricted_inv_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g⁻¹ • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have hAi : A⁻¹.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a⁻¹, Finset.inv_mem_inv ha⟩
  have h := restricted_smul_probability x S A⁻¹ hAi (by simpa using hsize)
  have hc : (A⁻¹.filter (fun g => g • x ∈ S)).card =
      (A.filter (fun g => g⁻¹ • x ∈ S)).card := by
    rw [← Finset.card_inv (A.filter (fun g => g⁻¹ • x ∈ S))]
    congr 1
    ext g
    simp
  simpa only [hc, Finset.card_inv] using h

end Problem355.UniformAction

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.AffineTripleOrbit`. -/

namespace OAI


namespace Problem355.AffineTripleOrbit
open Affine

variable {F V P ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem exists_linearEquiv_map [Finite ι] {u v : ι → V}
    (hu : LinearIndependent F u) (hv : LinearIndependent F v) :
    ∃ g : V ≃ₗ[F] V, ∀ i, g (u i) = v i := by
  classical
  let f := hu.linearCombinationEquiv.symm.trans hv.linearCombinationEquiv
  let : FiniteDimensional F (Submodule.span F (Set.range u)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range u)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have hi := hg (hu.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using hi.symm

instance linearTupleMulAction :
    MulAction (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  smul g u := ⟨g ∘ u.1, u.2.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem linearTuple_smul_apply
    (g : V ≃ₗ[F] V) (u : {u : ι → V // LinearIndependent F u}) (i : ι) :
    (g • u).1 i = g (u.1 i) := rfl

instance linearTuplePretransitive [Finite ι] :
    MulAction.IsPretransitive (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  exists_smul_eq u v := by
    obtain ⟨g, hg⟩ := exists_linearEquiv_map u.2 v.2
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem exists_affineEquiv_map [Finite ι] [AffineSpace V P]
    {p q : ι → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q)
    (i0 : ι) : ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i := by
  classical
  have hp' := (affineIndependent_iff_linearIndependent_vsub F p i0).mp hp
  have hq' := (affineIndependent_iff_linearIndependent_vsub F q i0).mp hq
  obtain ⟨g, hg⟩ := exists_linearEquiv_map hp' hq'
  refine ⟨AffineEquiv.ofLinearEquiv g (p i0) (q i0), ?_⟩
  intro i
  by_cases hi : i = i0
  · subst i
    simp [AffineEquiv.ofLinearEquiv_apply]
  · rw [AffineEquiv.ofLinearEquiv_apply, hg ⟨i, hi⟩]
    exact vsub_vadd (q i) (q i0)

theorem exists_affineEquiv_map_triple [AffineSpace V P]
    {p q : Fin 3 → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q) :
    ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i :=
  exists_affineEquiv_map hp hq 0

instance affineTupleMulAction [AffineSpace V P] :
    MulAction (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  smul g p := ⟨g ∘ p.1, g.affineIndependent_iff.mpr p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem affineTuple_smul_apply [AffineSpace V P]
    (g : P ≃ᵃ[F] P) (p : {p : ι → P // AffineIndependent F p}) (i : ι) :
    (g • p).1 i = g (p.1 i) := rfl

instance affineTuplePretransitive [Finite ι] [Nonempty ι] [AffineSpace V P] :
    MulAction.IsPretransitive (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  exists_smul_eq p q := by
    classical
    obtain ⟨g, hg⟩ := exists_affineEquiv_map p.2 q.2 (Classical.arbitrary ι)
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem affineIndependent_iff_succ_vsub {n : ℕ} (p : Fin (n + 1) → V) :
    AffineIndependent F p ↔
      LinearIndependent F (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub F p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))
      (f := fun i : {i : Fin (n + 1) // i ≠ 0} => p i - p 0)).symm

noncomputable def affineIndependentEquiv (n : ℕ) :
    {p : Fin (n + 1) → V // AffineIndependent F p} ≃
      V × {u : Fin n → V // LinearIndependent F u} where
  toFun p := (p.1 0, ⟨fun i => p.1 i.succ - p.1 0,
    (affineIndependent_iff_succ_vsub p.1).mp p.2⟩)
  invFun u := ⟨Fin.cons u.1 (fun i => u.2.1 i + u.1), by
    rw [affineIndependent_iff_succ_vsub]
    simpa using u.2.2⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

theorem card_affineIndependent_triple [Fintype F] :
    Nat.card {p : Fin 3 → (Fin 3 → F) // AffineIndependent F p} =
      Fintype.card F ^ 3 * (Fintype.card F ^ 3 - 1) *
        (Fintype.card F ^ 3 - Fintype.card F) := by
  rw [Nat.card_congr (affineIndependentEquiv (F := F) (V := Fin 3 → F) 2),
    Nat.card_prod, card_linearIndependent (by simp)]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_succ, mul_assoc]

noncomputable def inputShiftEquiv :
    (V ≃ᵃ[F] V) ≃ (V ≃ₗ[F] V) × V where
  toFun e := (e.linear, e.linear.symm (e 0))
  invFun u := AffineEquiv.ofLinearEquiv u.1 0 (u.1 u.2)
  left_inv e := by
    apply AffineEquiv.ext
    intro x
    simp only [AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero,
      vadd_eq_add, LinearEquiv.apply_symm_apply]
    simpa using (e.map_vadd 0 x).symm
  right_inv u := by
    apply Prod.ext
    · rfl
    · simp [AffineEquiv.ofLinearEquiv_apply]

@[simp] theorem inputShiftEquiv_symm_apply (g : V ≃ₗ[F] V) (a x : V) :
    (inputShiftEquiv.symm (g, a)) x = g (a + x) := by
  simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply, map_add, add_comm]

noncomputable def restrictedInputShiftEquiv (A : Set V) :
    {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} ≃ (V ≃ₗ[F] V) × A where
  toFun e := ((inputShiftEquiv e.1).1, ⟨(inputShiftEquiv e.1).2, e.2⟩)
  invFun u := ⟨inputShiftEquiv.symm (u.1, u.2.1), by simp⟩
  left_inv e := by
    apply Subtype.ext
    exact inputShiftEquiv.symm_apply_apply e.1
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply]

theorem card_restrictedInputShift (A : Set V) :
    Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} =
      Nat.card (V ≃ₗ[F] V) * Nat.card A := by
  rw [Nat.card_congr (restrictedInputShiftEquiv A), Nat.card_prod]

theorem card_affineEquiv :
    Nat.card (V ≃ᵃ[F] V) = Nat.card (V ≃ₗ[F] V) * Nat.card V := by
  rw [Nat.card_congr (inputShiftEquiv (F := F) (V := V)), Nat.card_prod]

theorem card_affineEquiv_le_two_restricted (A : Set V)
    (hA : Nat.card V ≤ 2 * Nat.card A) :
    Nat.card (V ≃ᵃ[F] V) ≤
      2 * Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} := by
  rw [card_affineEquiv, card_restrictedInputShift]
  simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (Nat.card (V ≃ₗ[F] V)) hA

end Problem355.AffineTripleOrbit

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.IndependentTupleCard`. -/

namespace OAI


open scoped BigOperators

namespace Problem355.IndependentTupleCard

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]

theorem affineIndependent_fin_iff {n : ℕ} (p : Fin (n+1) → V) :
    AffineIndependent K p ↔
      LinearIndependent K (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub K p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n+1)))
      (f := fun i : {x : Fin (n+1) // x ≠ 0} => p i -ᵥ p 0)).symm

def affineTupleEquiv (n : ℕ) :
    {p : Fin (n+1) → V // AffineIndependent K p} ≃
      V × {v : Fin n → V // LinearIndependent K v} where
  toFun p := (p.val 0, ⟨fun i => p.val i.succ - p.val 0,
    (affineIndependent_fin_iff K V p.val).mp p.property⟩)
  invFun xv := ⟨Fin.cons xv.1 (fun i => xv.2.val i + xv.1), by
    apply (affineIndependent_fin_iff K V _).mpr
    simpa using xv.2.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv xv := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

variable [Fintype K] [Finite V]

theorem card_affineIndependent {n : ℕ} (hn : n ≤ Module.finrank K V) :
    Nat.card {p : Fin (n+1) → V // AffineIndependent K p} =
      Nat.card V * ∏ i : Fin n,
        (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (affineTupleEquiv K V n), Nat.card_prod, card_linearIndependent hn]

theorem card_independent_pairs :
    Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_linearIndependent hn]
  simp [Fin.prod_univ_two]

theorem card_affineIndependent_triples :
    Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) *
        (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_affineIndependent K (Fin 3 → K) hn]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_two, mul_assoc]

end Problem355.IndependentTupleCard

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.AuxiliaryWeights`. -/

namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

attribute [local instance] Classical.propDecidable

section Families

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

theorem card_families_mem_le (Q : (ι → V) → Prop) (S : Finset V) :
    Fintype.card {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} ≤
      S.card ^ Fintype.card ι := by
  let f : {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} → (ι → S) :=
    fun p i => ⟨p.1.1 i, p.2 i⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hpq i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun, Fintype.card_coe] using h

end Families

section Affine

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev AffineFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // AffineIndependent K p}

theorem affine_family_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
        2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply] using h
    _ ≤ 2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end Affine

section AffineInverse

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem affine_family_inverse_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_inv_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ ≤ 2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply, AffineEquiv.inv_def] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end AffineInverse

section Linear

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev LinearFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // LinearIndependent K p}

theorem linear_family_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  let T : Finset (LinearFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.smul_probability (G := V ≃ₗ[K] V) p T
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (fun p : ι → V => LinearIndependent K p) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ = (T.card : ℝ) / Fintype.card (LinearFamily K V ι) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.linearTuple_smul_apply] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact div_le_div_of_nonneg_right hTr (by positivity)

open scoped Pointwise in
theorem linear_family_inverse_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  have hc :
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card =
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card := by
    rw [← Finset.card_inv
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S))]
    congr 1
    ext e
    simp
  rw [hc]
  exact linear_family_probability_le p S

end Linear

section Normalization

theorem cubic_space_denominators {q : ℝ} (hq : 2 ≤ q) :
    0 < q ^ 3 - 1 ∧ 0 < q ^ 3 - q ∧
      q ^ 3 ≤ 2 * (q ^ 3 - 1) ∧
      (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) ∧
      (q ^ 3) ^ 3 ≤ 4 * (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q))) := by
  have hq0 : 0 ≤ q := by linarith
  have hsq : 4 ≤ q ^ 2 := by nlinarith [sq_nonneg (q - 2)]
  have hcub : 4 * q ≤ q ^ 3 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hsq)]
  have hQ : 0 ≤ q ^ 3 := by positivity
  have h1 : q ^ 3 ≤ 2 * (q ^ 3 - 1) := by nlinarith
  have h2 : q ^ 3 ≤ 2 * (q ^ 3 - q) := by nlinarith
  have hp : (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) := by
    have h := mul_le_mul h1 h2 hQ (by nlinarith : 0 ≤ 2 * (q ^ 3 - 1))
    nlinarith
  refine ⟨by nlinarith, by nlinarith, h1, hp, ?_⟩
  have h := mul_le_mul_of_nonneg_left hp hQ
  nlinarith

theorem affine_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ 2 * s ^ 3 / D) (hden : Q ^ 3 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ 2 * C := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s ^ 3 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * Q ^ 3 / D := by field_simp
    _ ≤ 2 * C := by
      apply (div_le_iff₀ hD).2
      nlinarith

theorem pair_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s ^ 2 / D) (hden : Q ^ 2 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s ^ 2 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) * (Q ^ 2 / D) := by field_simp
    _ ≤ (Q / s) * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) := mul_comm _ _

theorem singleton_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s / D) (hden : Q ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) ^ 2 * (Q / D) := by field_simp
    _ ≤ (Q / s) ^ 2 * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) ^ 2 := mul_comm _ _

theorem affine_weight_le_eight {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 3 /
      (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q)))) :
    (q ^ 3 / s) ^ 3 * p ≤ 8 := by
  obtain ⟨h1, h2, -, -, hden⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  convert (affine_weight_le (by positivity) hs (by positivity) hp hden) using 1 ; norm_num

theorem pair_weight_le_four {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s ^ 2 / ((q ^ 3 - 1) * (q ^ 3 - q))) :
    (q ^ 3 / s) ^ 3 * p ≤ 4 * (q ^ 3 / s) := by
  obtain ⟨h1, h2, -, hden, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact pair_weight_le (by positivity) hs (by positivity) hp hden

theorem singleton_weight_le_two {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s / (q ^ 3 - 1)) :
    (q ^ 3 / s) ^ 3 * p ≤ 2 * (q ^ 3 / s) ^ 2 := by
  obtain ⟨h1, -, hden, -, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact singleton_weight_le (by positivity) hs h1 hp hden

end Normalization

section FiniteFieldWeights

variable {K : Type*} [Field K] [Fintype K]

theorem affine_triple_weight_le_eight
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (p : AffineFamily K (Fin 3 → K) (Fin 3))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤ 8 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hcard :
      (Nat.card (AffineFamily K (Fin 3 → K) (Fin 3)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 *
          (((Fintype.card K : ℝ) ^ 3 - 1) *
            ((Fintype.card K : ℝ) ^ 3 - Fintype.card K)) := by
    change (Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_affineIndependent_triples K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one, mul_assoc]
  simp only [Fintype.card_fin, hcard] at hp
  apply affine_weight_le_eight (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem linear_pair_weight_le_four
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (p : LinearFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 2)) : ℝ) =
        ((Fintype.card K : ℝ) ^ 3 - 1) *
          ((Fintype.card K : ℝ) ^ 3 - Fintype.card K) := by
    change (Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_independent_pairs K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard] at hp
  apply pair_weight_le_four (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem nonzero_vector_weight_le_two
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (x : Fin 3 → K) (hx : x ≠ 0)
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        e.symm x ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : LinearFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, linearIndependent_unique_iff.mpr hx⟩
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1 : 1 ≤ Fintype.card K ^ 3 :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 1)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 - 1 := by
    change (Nat.card {p : Fin 1 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [card_linearIndependent (by simp)]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fin.prod_univ_one, Fin.val_zero, pow_zero, Nat.cast_sub h1,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard, pow_one] at hp
  apply singleton_weight_le_two (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteFieldWeights

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]

def affineMapsWithInputShift (A : Finset V) : Finset (V ≃ᵃ[K] V) :=
  Finset.univ.filter (fun e => (AffineTripleOrbit.inputShiftEquiv e).2 ∈ A)

theorem affineMapsWithInputShift_halfDensity (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    Fintype.card (V ≃ᵃ[K] V) ≤ 2 * (affineMapsWithInputShift (K := K) A).card := by
  classical
  have h := AffineTripleOrbit.card_affineEquiv_le_two_restricted (F := K)
    (A : Set V) (by simpa [Nat.card_eq_fintype_card] using hA)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.mem_coe, affineMapsWithInputShift] using h

theorem affineMapsWithInputShift_nonempty (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    (affineMapsWithInputShift (K := K) A).Nonempty := by
  have h := affineMapsWithInputShift_halfDensity (K := K) A hA
  have hp : 0 < Fintype.card (V ≃ᵃ[K] V) := Fintype.card_pos
  apply Finset.card_pos.mp
  omega

theorem allowed_shift_affine_weight_le_eight
    {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (p : AffineFamily F (Fin 3 → F) (Fin 3))
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (A : Finset (Fin 3 → F))
    (hA : Fintype.card F ^ 3 ≤ 2 * A.card) :
    ((Fintype.card F : ℝ) ^ 3 / S.card) ^ 3 *
      ((((affineMapsWithInputShift (K := F) A).filter
        (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          (affineMapsWithInputShift (K := F) A).card) ≤ 8 := by
  have hA' : Fintype.card (Fin 3 → F) ≤ 2 * A.card := by simpa using hA
  exact affine_triple_weight_le_eight p S hS (affineMapsWithInputShift A)
    (affineMapsWithInputShift_nonempty A hA')
    (affineMapsWithInputShift_halfDensity A hA')

end Problem355.AuxiliaryWeights

end

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.AuxiliaryAffineWeights`. -/

namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

attribute [local instance] Classical.propDecidable

theorem sum_uniform_indicator {Ω : Type*} (A : Finset Ω) (P : Ω → Prop) :
    (∑ a : A, (A.card : ℝ)⁻¹ * (if P a.1 then 1 else 0)) =
      ((A.filter P).card : ℝ) / A.card := by
  classical
  rw [Finset.sum_coe_sort A (fun a : Ω => (A.card : ℝ)⁻¹ * (if P a then 1 else 0)),
    ← Finset.mul_sum, Finset.sum_boole]
  ring

theorem affine_pair_normalization {Q s p : ℝ} (hQ : 2 ≤ Q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 2 / (Q * (Q - 1))) :
    (Q / s) ^ 3 * p ≤ 4 * (Q / s) := by
  have hQ0 : 0 < Q := by linarith
  have hD : 0 < Q * (Q - 1) := mul_pos hQ0 (by linarith)
  have hp' : p / 2 ≤ s ^ 2 / (Q * (Q - 1)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      p ≤ 2 * s ^ 2 / (Q * (Q - 1)) := hp
      _ = (s ^ 2 / (Q * (Q - 1))) * 2 := by ring
  have hd : Q ^ 2 ≤ 2 * (Q * (Q - 1)) := by nlinarith
  have h := pair_weight_le hQ0.le hs hD hp' hd
  nlinarith

theorem affine_singleton_normalization {Q s p : ℝ} (hQ : 0 < Q) (hs : 0 < s)
    (hp : p ≤ 2 * s / Q) :
    (Q / s) ^ 3 * p ≤ 2 * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s / Q) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * (Q / s) ^ 2 := by field_simp

section FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

theorem affine_pair_weight_le_four
    (p : AffineFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 2)) =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) := by
    change Nat.card {p : Fin (1 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_one] at hp
  apply affine_pair_normalization
    (by exact_mod_cast (show 2 ≤ Fintype.card K ^ 3 by omega))
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem affine_singleton_weight_le_two
    (x : Fin 3 → K) (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => e.symm x ∈ S)).card : ℝ) / A.card) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : AffineFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, affineIndependent_of_subsingleton K _⟩
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 1)) = Fintype.card K ^ 3 := by
    change Nat.card {p : Fin (0 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_pow, pow_one] at hp
  apply affine_singleton_normalization (by positivity) (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

def affineInclusionWeight
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : ℝ :=
  ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
    (((A.filter (fun e => ∀ i, e.symm (p i) ∈ S)).card : ℝ) / A.card)

theorem affineInclusionWeight_nonneg {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : 0 ≤ affineInclusionWeight S A p := by
  unfold affineInclusionWeight
  positivity

theorem affineInclusionWeight_eq_uniform_sum {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p =
      ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
        (∑ e : A, (A.card : ℝ)⁻¹ *
          (if ∀ i, p i ∈ S.image (fun x => e.1 x) then 1 else 0)) := by
  classical
  have he (e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) :
      (∀ i, p i ∈ S.image e) ↔ (∀ i, e.symm (p i) ∈ S) := by
    constructor
    · intro h i
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (h i)
      simpa only [← hxe, e.symm_apply_apply] using hx
    · intro h i
      exact Finset.mem_image.mpr ⟨e.symm (p i), h i, e.apply_symm_apply (p i)⟩
  have hf : A.filter (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, p i ∈ S.image (fun x => e x)) =
      A.filter (fun e => ∀ i, e.symm (p i) ∈ S) := by
    ext e
    simp only [Finset.mem_filter, he]
  simp_rw [he]
  unfold affineInclusionWeight
  congr 1
  convert (sum_uniform_indicator A
    (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, e.symm (p i) ∈ S)).symm using 4 ; try simp
  ext e
  simp

theorem affineInclusionWeight_le_eight
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (hp : AffineIndependent K p) :
    affineInclusionWeight S A p ≤ 8 := by
  exact affine_triple_weight_le_eight ⟨p, hp⟩ S hS A hA hsize

theorem affineInclusionWeight_le_four_of_ne
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (i j : Fin 3) (hp : p i ≠ p j) :
    affineInclusionWeight S A p ≤ 4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  let t : AffineFamily K (Fin 3 → K) (Fin 2) :=
    ⟨![p i, p j], affineIndependent_of_ne K hp⟩
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    refine ⟨hea, ?_⟩
    simpa only [Fin.forall_fin_two, t, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro (he i) (he j)
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_pair_weight_le_four t S hS A hA hsize

theorem affineInclusionWeight_le_two
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p ≤ 2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => e.symm (p 0) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hea, he 0⟩
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => e.symm (p 0) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => e.symm (p 0) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_singleton_weight_le_two (p 0) S hS A hA hsize

end Problem355.AuxiliaryWeights

end

end OAI


