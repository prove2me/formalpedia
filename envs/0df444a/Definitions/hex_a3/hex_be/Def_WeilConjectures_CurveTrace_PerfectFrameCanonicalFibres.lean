-- Prove2me | Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
-- name    : WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:42.054987+00:00
-- url     : https://prove2.me/theorems/a3be6ac1-6b3c-5deb-8b4d-cab76d124cdc
-- title:
--   The regular coefficient sheaf of a frame cover and its stalks
-- statement:
--   Let $R$ be a finite frame cover of an abelian sheaf $L$ on $X_{ét}$ with finite coefficients $M$ (a finite étale surjective $P\to X$ with a trivialization $L|_P\cong\underline M$), and $\operatorname{Aut}M$ acting on $P$ by deck transformations.
--   - `coefficients R n`: the regular sheaf $\pi_*\underline{\mathbb Z/n}$ of $\pi:P\to X$ with its $\operatorname{Aut}M$-action; `action R n`: that action.
--   - `moduleObject R s n`: its stalk at a geometric point $s$ as a $\mathbb Z/n[\operatorname{Aut}M]$-module.
--   - `closureMap`, `closureIso`: the stalk does not change when $s$ is composed with an algebraic closure.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The regular coefficient sheaf of a frame cover and its stalks -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameCanonical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (n : ℕ)

/-- The regular sheaf of the frame cover with coefficients `ZMod n`. -/
abbrev coefficients := GaloisPush.regularSheaf R.P (zmodAb.{0} n)

/-- The action of the automorphisms of the coefficients on the regular sheaf. -/
def action : FrameCover.Group M →* End (coefficients R n) :=
  (GaloisPush.actionHom R.P (zmodAb.{0} n)).comp
    (FrameCover.deckGroupHom R.toRelRepr)

local instance fibre_additive :
    ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The stalk of the regular sheaf as a group-ring module. -/
def moduleObject : ModuleCat.{1} (FrameFibreModule.algebra R n) :=
  TorsionActions.throughModule (Scheme.pointSmallEtale s).sheafFiber n
    (coefficients R n) (GaloisPush.nsmul_regularZMod R.P n) (action R n)

/-- The map from the spectrum of an algebraic closure. -/
def closureMap : Spec (.of (AlgebraicClosure Ω)) ⟶ Spec (.of Ω) :=
  Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))

/-- The stalk module is unchanged by passing to an algebraic closure. -/
def closureIso : moduleObject R s n ≅
    FrameFibreModule.moduleObject R (closureMap (Ω := Ω) ≫ s) n :=
  TorsionActions.throughIso _ _ n (coefficients R n)
    (GaloisPush.nsmul_regularZMod R.P n) (action R n)
    (EtalePointExtension.sheafIso s (closureMap (Ω := Ω)))

variable [NeZero n]

end WeilConjectures.CurveTrace.FrameCanonical


