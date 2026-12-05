-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.E2_prime_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:25:44.806433+00:00
-- url     : https://prove2.me/submissions/55b5672b-5902-470f-bdc5-aad6231cdcf4

import Mathlib
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain
import Theorems.hex_39.hex_24.Thm_WeilConjectures_PoincareDuality_AcycLocal_baseA_piA1_eq
import Theorems.hex_6a.hex_63.Thm_WeilConjectures_PoincareDuality_AcycLocal_clopensDieLocally_of_idem
import Theorems.hex_b6.hex_45.Thm_WeilConjectures_PoincareDuality_AcycLocal_constLocally_of_clopens
import Theorems.hex_91.hex_9c.Thm_WeilConjectures_PoincareDuality_AcycLocal_idemDiesLocally_of_milnor
import Theorems.hex_25.hex_c0.Thm_WeilConjectures_PoincareDuality_AcycLocal_milnor_isPushout
import Theorems.hex_19.hex_ae.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorConnected_osh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.E2_prime_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [instance] EtNbhd.etale

section Local

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)
  (Λ : Ab.{1})

end Local

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

lemma idem_of_isPushout {R O L : CommRingCat.{0}} {P : CommRingCat.{0}} (φ : R ⟶ O) (ψ : R ⟶ L)
    (i : O ⟶ P) (j : L ⟶ P) (hP : IsPushout φ ψ i j) (hT : TensorConnected φ.hom ψ.hom)
    (m : P) (hm : IsIdempotentElem m) : m = 0 ∨ m = 1 := by
  let _ := φ.hom.toAlgebra; let _ := ψ.hom.toAlgebra
  let e := ((CommRingCat.isPushout_tensorProduct R O L).isoIsPushout _ _ hP).commRingCatIsoToRingEquiv
  have hm' : IsIdempotentElem (e.symm m) := hm.map e.symm
  rcases hT _ hm' with h0 | h1
  · left; rw [← e.apply_symm_apply m, h0, map_zero]
  · right; rw [← e.apply_symm_apply m, h1, map_one]

theorem milnorConnected_of_tensor
    (hP : IsPushout (baseA f a) (baseK t) (oshToMilnor t f a) (kToMilnor t f a))
    (hT : TensorConnected (baseA f a).hom (baseK t).hom) : MilnorConnected t f a :=
  idem_of_isPushout _ _ _ _ hP hT

end Milnor

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

attribute [local instance] WeilConjectures.PoincareDuality.AcycLocal.finite_Lam

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

section KeyLemma

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

theorem tensorConnected_A1 : TensorConnected (baseA (piA1 A) a).hom (baseK t).hom := by
  haveI hPm : (Px a).IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp ha₁
  have hPc : (Px a).comap Polynomial.C = IsLocalRing.maximalIdeal A := by
    have h := congrArg (fun x : Spec (.of A) ↦ (x : PrimeSpectrum A).asIdeal) ha₂
    exact h
  rw [baseA_piA1_eq a]
  exact tensorConnected_osh a hPc (baseK t).hom hK

theorem milnorConnected_A1 : MilnorConnected t (piA1 A) a :=
  milnorConnected_of_tensor t (piA1 A) a (milnor_isPushout t (piA1 A) a)
    (tensorConnected_A1 ℓ hA hℓ t a ha₁ ha₂ hK)

theorem idemDiesLocally_A1 : IdemDiesLocally t (piA1 A) a :=
  idemDiesLocally_of_milnor t (piA1 A) a (milnorConnected_A1 ℓ hA hℓ t a ha₁ ha₂ hK)

theorem clopensDieLocally_A1 : ClopensDieLocally t (piA1 A) a :=
  clopensDieLocally_of_idem t (piA1 A) a (idemDiesLocally_A1 ℓ hA hℓ t a ha₁ ha₂ hK)

theorem constLocally_A1 : ConstLocally t (piA1 A) a (Lam.{0} ℓ ν) :=
  constLocally_of_clopens t (piA1 A) a _ (clopensDieLocally_A1 ℓ hA hℓ t a ha₁ ha₂ hK)

end KeyLemma

section Assembly

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

theorem constLocally_of_etale (h : ConstLocally t (piA1 A) (a ≫ c) Λ) :
    ConstLocally t (c ≫ piA1 A) a Λ := by
  intro N x
  let N' : EtNbhd (a ≫ c) := ⟨N.U, N.u ≫ c, inferInstance, N.l, by rw [← Category.assoc, N.fac]⟩
  have key : ∀ g : N.U ⟶ Spec (.of A), g = N'.u ≫ piA1 A →
      ∀ y : SmallEtaleCohomology (fib t g) (const _ Λ) 0,
        ∃ (U' : Scheme.{0}) (w : U' ⟶ N.U) (_ : AlgebraicGeometry.Etale w)
          (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = N.l)
          (c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ Λ) 0),
          pullbackH (fibMap t g w) Λ 0 y = pullbackH (pullback.snd (w ≫ g) t) Λ 0 c₀ := by
    rintro g rfl y
    exact h N' y
  exact key _ (by simp [N']) x

variable (f : X ⟶ Spec (.of A))

end Assembly

section E2

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

omit [QuasiCompact c] [QuasiSeparated c] in

/-- Local acyclicity of the affine line in degree zero -/
theorem _root_.solution : ConstLocally t (c ≫ piA1 A) a (Lam.{0} ℓ ν) := by
  have ha₂' : ((a ≫ c) ≫ piA1 A) default = IsLocalRing.closedPoint A := by
    rw [Category.assoc]; exact ha₂
  exact constLocally_of_etale t c a _ (constLocally_A1 ℓ ν hA hℓ t (a ≫ c) ha₁ ha₂' hK)

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end
