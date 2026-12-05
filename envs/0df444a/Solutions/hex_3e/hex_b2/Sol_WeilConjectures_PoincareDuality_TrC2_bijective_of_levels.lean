-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.bijective_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:12.5684+00:00
-- url     : https://prove2.me/submissions/c134b8c8-8fa8-46d2-a53d-5e09181fffa3

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Theorems.hex_78.hex_c8.Thm_WeilConjectures_PoincareDuality_TrC2_mem_range_of_tors
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.bijective_of_levels`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Alg

lemma exists_tors {A : Type*} [AddCommGroup A] (eA : A ≃+ QlZl ℓ) (a : A) :
    ∃ ν : ℕ, ℓ ^ (ν + 1) • a = 0 := by
  obtain ⟨n, hn⟩ := CurveTr.exists_pow_smul_eq_zero ℓ (eA a)
  refine ⟨n, eA.injective ?_⟩
  rw [map_nsmul, map_zero, pow_succ', ← smul_smul, hn, smul_zero]

/-- A map between two copies of $\mathbb Q_\ell/\mathbb Z_\ell$ compatible with surjective finite levels is bijective -/
theorem _root_.solution {A'' A : Type*} [AddCommGroup A''] [AddCommGroup A] (φ : A'' →+ A)
    (eA'' : A'' ≃+ QlZl ℓ) (eA : A ≃+ QlZl ℓ) (B'' B : ℕ → Type*) [∀ ν, AddCommGroup (B'' ν)]
    [∀ ν, AddCommGroup (B ν)] (ι'' : ∀ ν, B'' ν →+ A'') (ι : ∀ ν, B ν →+ A)
    (φν : ∀ ν, B'' ν →+ B ν) (hι'' : ∀ ν, Function.Injective (ι'' ν))
    (hι : ∀ ν, Function.Injective (ι ν)) (hc'' : ∀ ν, Nat.card (B'' ν) = ℓ ^ (ν + 1))
    (hc : ∀ ν, Nat.card (B ν) = ℓ ^ (ν + 1)) (hk'' : ∀ ν (b : B'' ν), ℓ ^ (ν + 1) • b = 0)
    (hk : ∀ ν (b : B ν), ℓ ^ (ν + 1) • b = 0) (hφν : ∀ ν, Function.Surjective (φν ν))
    (hnat : ∀ ν b, φ (ι'' ν b) = ι ν (φν ν b)) : Function.Bijective φ := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨ν, hν⟩ := exists_tors ℓ eA'' x
    obtain ⟨b, rfl⟩ := mem_range_of_tors ℓ eA'' ν (ι'' ν) (hι'' ν) (hc'' ν) (hk'' ν) x hν
    have h1 : φν ν b = 0 := hι ν (by rw [← hnat, hx, map_zero])
    haveI : Finite (B'' ν) := Nat.finite_of_card_ne_zero (by
      rw [hc'' ν]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
    have hb : Function.Bijective (φν ν) :=
      (hφν ν).bijective_of_nat_card_le (by rw [hc'' ν, hc ν])
    rw [hb.1 (h1.trans (map_zero _).symm), map_zero]
  · intro y
    obtain ⟨ν, hν⟩ := exists_tors ℓ eA y
    obtain ⟨b, rfl⟩ := mem_range_of_tors ℓ eA ν (ι ν) (hι ν) (hc ν) (hk ν) y hν
    obtain ⟨a, rfl⟩ := hφν ν b
    exact ⟨ι'' ν a, hnat ν a⟩

end Alg

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
