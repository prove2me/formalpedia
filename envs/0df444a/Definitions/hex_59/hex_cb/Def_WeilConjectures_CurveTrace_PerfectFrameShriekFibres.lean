-- Prove2me | Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
-- name    : WeilConjectures_CurveTrace_PerfectFrameShriekFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:13:47.96597+00:00
-- url     : https://prove2.me/theorems/59cb6811-be96-547f-8256-9ac70caf9cc4
-- title:
--   Extension by zero of the regular sheaf from an open
-- statement:
--   Let $R$ be a finite frame cover of an abelian sheaf $L$ on $X_{ét}$ with finite coefficients $M$ (a finite étale surjective $P\to X$ with a trivialization $L|_P\cong\underline M$), and $\operatorname{Aut}M$ acting on $P$ by deck transformations, over an open $U\subseteq X$. `coefficients U R n`: $U_!$ of the regular sheaf $\pi_*\underline{\mathbb Z/n}$ of $\pi:P\to X$ with its $\operatorname{Aut}M$-action, killed by $n$; `action`: its action; `moduleObject U R n s`: its stalk as a group-ring module; `openFibreIso`: stalks at points of $U$ are those before extension; stalks outside $U$ vanish.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of the regular sheaf from an open -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M) (n : ℕ)

/-- The extension by zero of the regular sheaf of a frame cover over an open. -/
abbrev coefficients := (shriek U.ι).obj (FrameCanonical.coefficients R n)

theorem killed : n • 𝟙 (coefficients U R n) = 0 :=
  TorsionActions.mapKilled (shriek U.ι) n _ (GaloisPush.nsmul_regularZMod R.P n)

/-- The induced action on the extension by zero. -/
def action : FrameCover.Group M →* End (coefficients U R n) :=
  TorsionActions.mappedAction (shriek U.ι) _ (FrameCanonical.action R n)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

local instance fibre_additive {T : Scheme.{0}} (t : Spec (.of Ω) ⟶ T) :
    (sf (Scheme.pointSmallEtale t)).Additive := Functor.additive_of_preserves_binary_products _

/-- The stalk of the extended regular sheaf as a group-ring module. -/
def moduleObject : ModuleCat.{1} (FrameFibreModule.algebra R n) :=
  TorsionActions.throughModule (sf (Scheme.pointSmallEtale s)) n
    (coefficients U R n) (killed U R n) (action U R n)

/-- Stalks of an extension by zero at points of the open. -/
def openFibreIso (t : Spec (.of Ω) ⟶ U.toScheme) :
    shriek U.ι ⋙ sf (Scheme.pointSmallEtale (t ≫ U.ι)) ≅ sf (Scheme.pointSmallEtale t) :=
  Functor.isoWhiskerLeft (shriek U.ι) (sheafFiberPullbackIso U.ι t) ≪≫
    (Functor.associator (shriek U.ι) (smallEtalePullback U.ι) _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft (shriek U.ι) (restrIsoPullback U.ι).symm ≪≫
          (asIso (shriekAdj U.ι).unit).symm) _ ≪≫ Functor.leftUnitor _

variable [NeZero n]

theorem zero_outside (hs : s default ∉ U) :
    IsZero ((sf (Scheme.pointSmallEtale s)).obj (coefficients U R n)) := by
  let : IsEmpty ↑(pullback U.ι s) := ⟨fun z => by
    have hw : U.ι (pullback.fst U.ι s z) = s default := by
      calc
        _ = s (pullback.snd U.ι s z) := congrArg (fun f : pullback U.ι s ⟶ X => f z) pullback.condition
        _ = s default := congrArg s (Subsingleton.elim _ _)
    have hm : U.ι (pullback.fst U.ι s z) ∈ U := (pullback.fst U.ι s z).property
    exact hs (hw ▸ hm)⟩
  have hz := (sf (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω))))).map_isZero
    (isZero_pullback_shriek U.ι s (FrameCanonical.coefficients R n))
  have hz' := IsZero.of_iso hz ((sheafFiberPullbackIso s (𝟙 (Spec (.of Ω)))).app (coefficients U R n))
  simpa only [Category.id_comp] using hz'

end WeilConjectures.CurveTrace.FrameShriek


