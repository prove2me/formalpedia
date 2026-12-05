-- Prove2me | Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc
-- name    : WeilConjectures_PoincareDuality_FundSuccEtaleLoc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:05:14.902506+00:00
-- url     : https://prove2.me/theorems/44889e09-c1eb-5f05-92b9-8b903e381cb4
-- title:
--   Compactly supported direct images are étale local on the base
-- statement:
--   For $\bar f:P\to S$ and étale separated quasi-compact $\tau:T\to S$: `locP`, `locW`, `locJ` the base changes; `ShriekLocProp fbar`: higher compactly supported direct images commute with this base change; generator sheaves of the identity are constant (`genTermIso`) and compose (`shriekGenCompIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
import Definitions.hex_4b.hex_6e.Def_WeilConjectures_PoincareDuality_FundSuccRestrConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported direct images are étale local on the base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Loc

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S)

/-- The base change `P ×_S T`. -/
abbrev locP : Scheme.{0} := pullback fbar τ

/-- The projection `P ×_S T ⟶ T`. -/
abbrev locF : locP fbar τ ⟶ T := pullback.snd fbar τ

/-- The base change of the open `W`. -/
abbrev locW : Scheme.{0} := pullback j (pullback.fst fbar τ)

/-- The open immersion of `locW` into `locP`. -/
abbrev locJ : locW j fbar τ ⟶ locP fbar τ := pullback.snd j (pullback.fst fbar τ)

/-- The projection `locW ⟶ W`. -/
abbrev locπ : locW j fbar τ ⟶ W := pullback.fst j (pullback.fst fbar τ)

variable [Etale τ] [QuasiCompact fbar] [QuasiSeparated fbar]

end Loc

/-- Higher compactly supported direct images commute with étale base change. -/
def ShriekLocProp {S P : Scheme.{0}} (fbar : P ⟶ S) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ] ⦃W : Scheme.{0}⦄
    (j : W ⟶ P) [IsOpenImmersion j] (q : ℕ),
    ∃ c : RfShriek.higher (locJ j fbar τ) (locF fbar τ) q ⋙ shriek τ ⟶
        shriek (locπ j fbar τ) ⋙ RfShriek.higher j fbar q,
      ∀ G, HenselPair.IsTorsionSheaf G → IsIso (c.app G)

section LocUse

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end LocUse

section Gen

variable (ℓ : ℕ) [Fact ℓ.Prime] {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j]
  (fbar : P ⟶ S) {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Gen

section Factor

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Counit

open TorsionColim Opposite

/-- The generator sheaf of the terminal object is the constant sheaf `ℤ/N`. -/
def genTermIso (T : Scheme.{0}) (N : ℕ) : genSheaf (termObj T) N ≅ const T (zmodAb N) :=
  have hF : (restr (termObj T).hom).FullyFaithful :=
    Functor.FullyFaithful.ofIso (Functor.FullyFaithful.id _) (restrIdIso T).symm
  have : (restr (termObj T).hom).Full := hF.full
  have : (restr (termObj T).hom).Faithful := hF.faithful
  have hI : IsIso (((shriekAdj (termObj T).hom).homEquiv (const (termObj T).left (zmodAb N))
      (const T (zmodAb N))).symm (RestrConst.restrConstIso (termObj T).hom (zmodAb N)).inv) := by
    rw [(shriekAdj (termObj T).hom).homEquiv_counit]; infer_instance
  @asIso _ _ _ _ (((shriekAdj (termObj T).hom).homEquiv (const (termObj T).left (zmodAb N))
      (const T (zmodAb N))).symm (RestrConst.restrConstIso (termObj T).hom (zmodAb N)).inv) hI

end Counit

/-- The generator sheaf of a composite `k ≫ π` is `π_!` of that of `k`. -/
def shriekGenCompIso {X Y Z : Scheme.{0}} (k : Z ⟶ Y) [Etale k] (π : Y ⟶ X) [Etale π] (ν : ℕ) :
    shriekGen ℓ (k ≫ π) ν ≅ (shriek π).obj (shriekGen ℓ k ν) :=
  shriekGenIso ℓ (k ≫ π) ν ≪≫ (shriekCompIso k π).app _ ≪≫
    (shriek π).mapIso (shriekGenIso ℓ k ν).symm

variable {S P W : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
  {T : Scheme.{0}} (τ : T ⟶ S) [Etale τ] [IsSeparated τ] [QuasiCompact τ]

end Factor

end WeilConjectures.PoincareDuality.FundSucc


