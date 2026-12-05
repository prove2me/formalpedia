-- Prove2me | Definitions.hex_a4.hex_22.Def_WeilConjectures_TraceFormula_FinitenessRadGenFrob
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenFrob
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:06.396443+00:00
-- url     : https://prove2.me/theorems/a422826d-dde6-5425-ae0e-fbbea8e62def
-- title:
--   Frobenius twists and radicial data
-- statement:
--   - `FrobTw B e`: a copy of $B$ seen as a $B$-algebra through the $e$-th iterated Frobenius (`frobAlg`); a domain and integrally closed when $B$ is (instances).
--   - `finite_iterateFrobenius`: Frobenius is finite on algebras of finite type over a perfect field.
--   - `radicialDataFrob K A ha e`: the radicial data over $A_a$ given by `FrobTw` (`isFiniteRadicialExt_frob`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso
import Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt
import Definitions.hex_77.hex_67.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrink

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frobenius twists and radicial data -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

/-- A copy of `B`, to be viewed as a `B`-algebra through an iterated Frobenius. -/
def FrobTw (B : Type) (_e : ℕ) : Type := B

/-- `FrobTw B e` is a commutative ring. Registered as an instance. -/
instance instCommRingFrobTw (B : Type) [CommRing B] (e : ℕ) : CommRing (FrobTw B e) := inferInstanceAs (CommRing B)

/-- `FrobTw B e` is a domain when `B` is. Registered as an instance. -/
instance instIsDomainFrobTw (B : Type) [CommRing B] [IsDomain B] (e : ℕ) : IsDomain (FrobTw B e) :=
  inferInstanceAs (IsDomain B)

/-- `FrobTw B e` is integrally closed when `B` is. Registered as an instance. -/
instance instIsIntegrallyClosedFrobTwOfIsDomain (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (e : ℕ) :
    IsIntegrallyClosed (FrobTw B e) := inferInstanceAs (IsIntegrallyClosed B)

theorem finite_iterateFrobenius (K B : Type) [Field K] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (q : ℕ) [ExpChar K q] [ExpChar B q] [PerfectRing K q] (e : ℕ) :
    (iterateFrobenius B q e).Finite := by
  apply RingHom.IsIntegral.to_finite
  · intro y
    refine ⟨Polynomial.X ^ q ^ e - Polynomial.C y,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (expChar_pos B q).ne'), ?_⟩
    simp [iterateFrobenius_def]
  · let σ : K →+* K := (iterateFrobeniusEquiv K q e).symm.toRingHom
    have h : (iterateFrobenius B q e).comp ((algebraMap K B).comp σ) = algebraMap K B := by
      ext k
      change (algebraMap K B (σ k)) ^ q ^ e = algebraMap K B k
      rw [← map_pow]
      congr 1
      have := (iterateFrobeniusEquiv K q e).apply_symm_apply k
      rwa [iterateFrobeniusEquiv_def] at this
    have hft : (algebraMap K B).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    rw [← h] at hft
    exact RingHom.FiniteType.of_comp_finiteType hft

section Data

variable (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0) [IsIntegrallyClosed (Localization.Away a)] (e : ℕ)

local notation "B" => Localization.Away a

omit [IsIntegrallyClosed (Localization.Away a)] in
include ha in
lemma isDomain_away : IsDomain B :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

omit [IsIntegrallyClosed (Localization.Away a)] in
include ha in
lemma injective_algebraMap_away : Function.Injective (algebraMap A B) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

/-- `FrobTw B e` as a `B`-algebra through the `e`-th iterated Frobenius. -/
abbrev frobAlg : Algebra B (FrobTw B e) :=
  letI : IsDomain B := isDomain_away A ha
  (iterateFrobenius B (ringExpChar B) e).toAlgebra

include K ha in

theorem isFiniteRadicialExt_frob :
    letI := frobAlg A ha e
    IsFiniteRadicialExt B (FrobTw B e) (ringExpChar B) := by
  letI := frobAlg A ha e
  have : IsDomain B := isDomain_away A ha
  have hKq : ringExpChar K = ringExpChar B := by
    rw [ringExpChar_eq_of_injective (algebraMap A B) (injective_algebraMap_away A ha),
      ringExpChar_eq_of_injective (algebraMap K A) (algebraMap K A).injective]
  set q := ringExpChar B
  have : ExpChar B q := ringExpChar.expChar B
  have : ExpChar K q := hKq ▸ ringExpChar.expChar K
  have : PerfectRing K q := PerfectField.toPerfectRing q
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A B)
  refine ⟨finite_iterateFrobenius K B q e, ?_, fun b ↦ ⟨e, b, rfl⟩⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  change x ^ q ^ e = 0 at hx
  exact pow_eq_zero_iff (pow_ne_zero _ (expChar_pos B q).ne') |>.mp hx

/-- Radicial data over `A_a` given by the Frobenius twist of `A_a`. -/
def radicialDataFrob : RadicialData K A a :=
  letI := frobAlg A ha e
  have : IsDomain B := isDomain_away A ha
  have hE := isFiniteRadicialExt_frob K A ha e
  letI : Algebra A (FrobTw B e) := ((algebraMap B (FrobTw B e)).comp (algebraMap A B)).toAlgebra
  letI : Algebra K (FrobTw B e) := ((algebraMap A (FrobTw B e)).comp (algebraMap K A)).toAlgebra
  { A' := FrobTw B e
    tower := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    towerK := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    finite := hE.1
    surjective := surjective_spec hE
    universallyInjective := universallyInjective_spec hE
    pow_mem := fun b ↦ by
      refine ⟨e, b, ?_⟩
      rw [← ringExpChar_eq_of_injective (algebraMap A B) (injective_algebraMap_away A ha)]
      rfl }

end Data

end WeilConjectures.TraceFormula.Finiteness


