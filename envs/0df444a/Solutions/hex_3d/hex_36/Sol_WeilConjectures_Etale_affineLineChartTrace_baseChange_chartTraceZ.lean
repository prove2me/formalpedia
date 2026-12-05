-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineChartTrace_baseChange_chartTraceZ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:26.091347+00:00
-- url     : https://prove2.me/submissions/44c7174b-c2b5-419a-8652-8a9a1653ed4e

import Mathlib
import Definitions.hex_9b.hex_c2.Def_WeilConjectures_Etale_ChartTraceZHeavy
import Theorems.hex_40.hex_39.Thm_WeilConjectures_Etale_affineLineChartTrace_baseChange_conj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineChartTrace_baseChange_chartTraceZ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.Etale.TorsionColim (zmodAb)

namespace WeilConjectures.Etale

set_option Elab.async false

open WeilConjectures.PoincareDuality.CurveTr (Lseq) in
set_option backward.isDefEq.respectTransparency.types false in

/-- Chart traces at integral coefficients are compatible with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) {ζ : A} {ζ' : A'} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ') (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (Lseq ℓ).obj ν) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (chartTraceZ ℓ K hℓ A u c cf.j cf.p cf.fac hf ν hζ hu E) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) (zmodAb (ℓ ^ (ν + 1)))).hom =
      (higherShriekBaseChange cf.j cf.p cf'.j cf'.p hJf hPf 2).app (const X (zmodAb (ℓ ^ (ν + 1)))) ≫
        (RfShriek.higher cf'.j cf'.p 2).map (constIso vX (zmodAb (ℓ ^ (ν + 1)))).hom ≫
        chartTraceZ ℓ K hℓ A' u' c' cf'.j cf'.p cf'.fac hf' ν hζ' hu' E :=
  (by have hk := (affineLineChartTrace_baseChange_conj ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf ν hζ hu hζ' hu' hroot E); exact hk)

end WeilConjectures.Etale
end

end
