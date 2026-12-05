-- Prove2me | Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain
-- name    : WeilConjectures_PoincareDuality_AcycLocalMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:56.060518+00:00
-- url     : https://prove2.me/theorems/d6143a0b-934f-5fe5-9e56-dda909f67f13
-- title:
--   Killing classes on étale neighbourhoods
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. `Kills v u x`: the class $x$ of the fibre dies after pullback along $u$; `KillsConst`: it becomes constant; neighbourhoods have an identity and products (`EtNbhd.id`, `EtNbhd.prod`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_53.hex_e2.Def_WeilConjectures_PoincareDuality_AcycLocalAffineCurve
import Definitions.hex_ac.hex_04.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Killing classes on étale neighbourhoods -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

local instance finite_Lam (ℓ ν : ℕ) [Fact ℓ.Prime] : Finite (ToType (Lam.{0} ℓ ν)) :=
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  inferInstanceAs (Finite (ULift (ZMod (ℓ ^ (ν + 1)))))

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

end KeyLemma

section Assembly

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

variable (f : X ⟶ Spec (.of A))

/-- The map of fibres induced by a composite. -/
def fibMapComp {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fib t ((h' ≫ u) ≫ f) ⟶ fib t (u ≫ f) :=
  pullback.map ((h' ≫ u) ≫ f) t (u ≫ f) t h' (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The class `x` dies after pullback along `u`. -/
def Kills (v : ℕ) {U : Scheme.{0}} (u : U ⟶ X)
    (x : SmallEtaleCohomology (fib t f) (const _ Λ) v) : Prop :=
  pullbackH (fibMap t f u) Λ v x = 0

/-- The class `x` becomes constant after pullback along `u`. -/
def KillsConst {U : Scheme.{0}} (u : U ⟶ X)
    (x : SmallEtaleCohomology (fib t f) (const _ Λ) 0) : Prop :=
  ∃ c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ Λ) 0,
    pullbackH (fibMap t f u) Λ 0 x = pullbackH (pullback.snd (u ≫ f) t) Λ 0 c₀

/-- The identity étale neighbourhood. -/
def EtNbhd.id : EtNbhd a := ⟨X, 𝟙 X, inferInstance, a, Category.comp_id a⟩

/-- The product of two étale neighbourhoods. -/
def EtNbhd.prod (N₁ N₂ : EtNbhd a) : EtNbhd a where
  U := pullback N₁.u N₂.u
  u := pullback.fst N₁.u N₂.u ≫ N₁.u
  etale := inferInstance
  l := pullback.lift N₁.l N₂.l (by rw [N₁.fac, N₂.fac])
  fac := by rw [pullback.lift_fst_assoc, N₁.fac]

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

end E2

end WeilConjectures.PoincareDuality.AcycLocal


