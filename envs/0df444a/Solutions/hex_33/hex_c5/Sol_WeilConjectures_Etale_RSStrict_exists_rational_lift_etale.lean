-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.exists_rational_lift_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:15.78488+00:00
-- url     : https://prove2.me/submissions/ca175f14-1998-4121-bf30-44144d630c44

import Mathlib
import Definitions.hex_7f.hex_ed.Def_WeilConjectures_PoincareDuality_FundSuccElemFib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.exists_rational_lift_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

end Rel

theorem isClosed_singleton_of_locallyQuasiFinite {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) (hy : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) := by
  have hF : IsClosed (f ⁻¹' {f x}) := hy.preimage f.continuous
  have := (f.isDiscrete_preimage_singleton (f x)).to_subtype
  have hc : IsClosed ({⟨x, rfl⟩} : Set (f ⁻¹' {f x})) := isClosed_discrete _
  have := hF.isClosedMap_subtype_val _ hc
  simpa using this

section E6

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] {B' : Type} [CommRing B']
  (φ : B →+* B')

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

end E6

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale.RSStrict

/-- Rational points lift along étale morphisms over an algebraically closed field -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {Y U : Scheme.{0}}
    (a : Spec (.of K) ⟶ Y) (j : U ⟶ Y) [Etale j] (y : U) (hy : j y = a default) :
    ∃ b : Spec (.of K) ⟶ U, b ≫ j = a ∧ b default = y := by
  have hr : y ∈ Set.range (pullback.fst j a) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨default, hy.symm⟩
  obtain ⟨x, rfl⟩ := hr
  let p := pullback.snd j a
  have hc : IsClosed ({p x} : Set (Spec (.of K))) := by
    rw [show ({p x} : Set (Spec (.of K))) = Set.univ from Set.eq_univ_of_forall
      (fun z => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))]
    exact isClosed_univ
  have hx := WeilConjectures.PoincareDuality.FundSucc.isClosed_singleton_of_locallyQuasiFinite p x hc
  let b := pointOfClosedPoint p x hx
  exact ⟨b ≫ pullback.fst j a,
    by rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp],
    by rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]⟩

end WeilConjectures.Etale.RSStrict
end

end
