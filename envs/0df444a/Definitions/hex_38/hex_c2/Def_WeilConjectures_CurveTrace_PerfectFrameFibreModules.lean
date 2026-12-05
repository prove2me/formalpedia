-- Prove2me | Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
-- name    : WeilConjectures_CurveTrace_PerfectFrameFibreModules
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:23.748181+00:00
-- url     : https://prove2.me/theorems/38c2bfe6-1287-574a-b997-c1ec68971d75
-- title:
--   Stalks of the regular sheaf as group-ring modules
-- statement:
--   Let $R$ be a finite frame cover of an abelian sheaf $L$ on $X_{ét}$ with finite coefficients $M$ (a finite étale surjective $P\to X$ with a trivialization $L|_P\cong\underline M$), and $\operatorname{Aut}M$ acting on $P$ by deck transformations. `algebra R m` $=\mathbb Z/m[\operatorname{Aut}M]$; `fibre R s n`: the stalk at $s$ of the regular sheaf $\pi_*\underline{\mathbb Z/n}$ of $\pi:P\to X$ with its $\operatorname{Aut}M$-action, killed by $n$; `action`: the induced action; `moduleObject`: the resulting module; `baseModule n` $=\mathbb Z/n$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_94.Def_WeilConjectures_CurveTrace_PerfectCoinducedValues
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
import Definitions.hex_54.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the regular sheaf as group-ring modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameFibreModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (n : ℕ)

/-- The group ring of the automorphism group of the coefficients over `ZMod m`. -/
abbrev algebra (_R : FiniteFrameCover L M) (m : ℕ) :=
  MonoidAlgebra (ZMod m) (FrameCover.Group M)
/-- The stalk of the regular sheaf at a geometric point. -/
abbrev fibre := ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj
  (GaloisPush.regularSheaf R.P (zmodAb.{0} n))

local instance perfectFrameFibreModulesAdditive : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

omit [Finite M] in
theorem killed : n • 𝟙 (fibre R s n) = 0 := by
  rw [← (Scheme.pointSmallEtale s).sheafFiber.map_id, ← Functor.map_nsmul,
    GaloisPush.nsmul_regularZMod, Functor.map_zero]

/-- The action of the automorphism group on the stalk. -/
def action : FrameCover.Group M →* End (fibre R s n) :=
  (((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).mapEnd
    (GaloisPush.regularSheaf R.P (zmodAb.{0} n))).comp
      ((GaloisPush.actionHom R.P (zmodAb.{0} n)).comp
        (FrameCover.deckGroupHom R.toRelRepr))

/-- The stalk as a group-ring module. -/
def moduleObject : ModuleCat.{1} (algebra R n) :=
  TorsionActions.moduleObject n (fibre R s n) (killed R s n) (action R s n)

variable (t : FibPt R.P.hom s)

/-- `ZMod n` as a module over itself in universe `1`. -/
abbrev baseModule := ModuleCat.of (ZMod n) (ULift.{1} (ZMod n))

variable [NeZero n]

end WeilConjectures.CurveTrace.FrameFibreModule


