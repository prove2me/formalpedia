-- Prove2me | Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport
-- name    : WeilConjectures_CurveTrace_PerfectFiniteSupport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:06.063003+00:00
-- url     : https://prove2.me/theorems/18ac0a6e-6aff-585c-9657-85b49565225a
-- title:
--   Sheaves with finite sections at closed points
-- statement:
--   `FinitePointSections T`: for every closed point $x$, $H^0(\operatorname{Spec}\kappa(x),T|_x)$ is finite; this passes to subsheaves. A pushforward from a closed subscheme is supported on it.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
import Definitions.hex_62.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFiniteLcc
import Definitions.hex_a6.hex_7b.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves with finite sections at closed points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

/-- Global sections of the restriction to every closed point are finite. -/
def FinitePointSections (T : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ x : X, IsClosed ({x} : Set X) →
    Finite (((smallEtalePullback (X.fromSpecResidueField x)).obj T).H 0)

theorem finitePointSections_of_mono {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) [Mono φ] (hG : FinitePointSections G) : FinitePointSections F := by
  intro x hx
  have := hG x hx
  exact Finite.of_injective _ (injective_H_map_zero
    ((smallEtalePullback (X.fromSpecResidueField x)).map φ))

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

theorem suppIn_closed_push (G : SmallEtaleAbelianSheaf Z) :
    SuppIn ((smallEtalePushforward i).obj G) (Set.range i) := by
  intro V hV
  have : IsEmpty ((smallEtaleBaseChange i).obj V).left := by
    refine ⟨fun w => hV (pullback.fst V.hom i w) ?_⟩
    exact ⟨pullback.snd V.hom i w,
      congrArg (fun g => g w) (pullback.condition (f := V.hom) (g := i)).symm⟩
  exact (AddCommGrpCat.isZero_iff_subsingleton).1
    (isZero_obj_of_isEmpty G ((smallEtaleBaseChange i).obj V))

end WeilConjectures.CurveTrace


