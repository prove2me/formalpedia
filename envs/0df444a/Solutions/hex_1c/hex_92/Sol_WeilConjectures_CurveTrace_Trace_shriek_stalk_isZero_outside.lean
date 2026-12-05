-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:10:03.812411+00:00
-- url     : https://prove2.me/submissions/44ae9e14-7994-42d5-8b04-588bdefa6b55

import Mathlib
import Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Frobenius

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  [IsFinite c]
  (j : U ⟶ X)
  [IsOpenImmersion j]

end Frobenius

section FrobeniusPow

variable {κ : Type}
  [Field κ]
  [Finite κ]
  (p : ℕ)
  [Fact p.Prime]
  [CharP κ p]
  {X U : Scheme.{0}}
  (c : X ⟶ Spec (.of κ))
  [IsFinite c]
  (j : U ⟶ X)
  [IsOpenImmersion j]

end FrobeniusPow

section StalkGeneral

variable {V Y W : Scheme.{0}}
  (i : V ⟶ Y)
  [IsOpenImmersion i]

/-- Stalks of an extension by zero vanish off the open -/
theorem _root_.solution {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (hs : ∀ v, i v ≠ s default) (G : SmallEtaleAbelianSheaf V) :
    IsZero ((sf (Scheme.pointSmallEtale s)).obj ((shriek i).obj G)) := by
  letI : IsEmpty ↑(pullback i s) := ⟨fun z => by
    have hw : i (pullback.fst i s z) = s default := by
      calc
        _ = s (pullback.snd i s z) := congrArg (fun f : pullback i s ⟶ Y => f z) pullback.condition
        _ = s default := congrArg s (Subsingleton.elim _ _)
    exact hs _ hw⟩
  have hz := (sf (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω))))).map_isZero
    (isZero_pullback_shriek i s G)
  have hz' := IsZero.of_iso hz
    ((sheafFiberPullbackIso s (𝟙 (Spec (.of Ω)))).app ((shriek i).obj G))
  simpa only [Category.id_comp] using hz'

end StalkGeneral

end WeilConjectures.CurveTrace.Trace
end

end
