-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.curveGlobalFiniteCorner_relativeTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:49.460411+00:00
-- url     : https://prove2.me/submissions/c8b8d626-12c8-4578-9999-cf9da2b79de9

import Mathlib
import Definitions.hex_d1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy
import Definitions.hex_1c.hex_e2.Def_WeilConjectures_PoincareDuality_TraceFKCurveLineFibreCornerHeavy
import Theorems.hex_63.hex_80.Thm_WeilConjectures_PoincareDuality_TraceFK_curveFiniteTransfer_restriction
import Theorems.hex_94.hex_38.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_projectiveFibreClass_res
import Theorems.hex_a1.hex_61.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_relativeTransferClass_openFinite
import Theorems.hex_cf.hex_90.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineRelativeTrace_of_fibreClass
import Theorems.hex_15.hex_f1.Thm_WeilConjectures_PoincareDuality_TraceFK_relativeCurveTransferClass_degree

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.curveGlobalFiniteCorner_relativeTrace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (tP constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK

/-- The germ of the global finite corner is read by the curve trace of the restricted class -/
theorem _root_.solution
    (K : Type) [Field K] [PerfectField K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    {U P U' P' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ P1 A) (j' : U' ⟶ P') (p' : P' ⟶ P1 Ω)
    [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
    {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) (hmΩ : (m : Ω) ≠ 0)
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    let C := (shriek j).obj (constZN U m)
    let e := (shriekCartesianIso j i u j' hJ).hom.app (constZN U m) ≫
      (shriek j').map (constIso u (ZN.{0} m)).hom
    let z' := Sheaf.H.map e 2
      (pullbackCoeff i ((smallEtalePullbackPushforwardAdjunction i).unit.app C) 2 z)
    (Scheme.pointSmallEtale
      (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
        (affineLineRelativeTraceIso K m hζ hu hm hmA).hom
        (curveGlobalFiniteCornerToAffineStalk ρ m j p z) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} m)
        ⟨chartCurveTraceValue j' p' (P1.π Ω) m hmΩ (isPrimitiveRoot_map m hζ hu ρ) z'⟩ := by
  intro C e z'
  let s := Spec.map (CommRingCat.ofHom ρ)
  let q := 𝟙 (Spec (.of Ω))
  let Φ := Scheme.pointSmallEtale q
  let Ψ := Scheme.pointSmallEtale (q ≫ s)
  let G := constZN (P1 A) m
  let R := (higherDirectImage (P1.π A) 2).obj G
  let t := Sheaf.H.map (openFiniteConstTrace j p (ZN.{0} m)) 2
    ((HFiniteEquiv p C 2).symm z)
  let x := extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 A))) G 2 t
  let ε := (affineLineHigherExcision A).app (ZN.{0} m)
  let b := Ψ.toPresheafFiber (topEtale _) (tP (q ≫ s)) R.obj
    (higherGlobalSection (P1.π A) 2 x)
  let y := curveGlobalFiniteCornerToAffineStalk ρ m j p z
  have htransfer := curveFiniteTransfer_restriction j p j' p' hJ hP (ZN.{0} m) z
  have hx : res v G 2 x = relativeCurveTransferClass v m j' p' z' := by
    rw [curve_projectiveFibreClass_res v m t, htransfer,
      curve_relativeTransferClass_openFinite v m j' p' z']
  have hg := higherGlobalSection_germ_baseChange h q 2 x
  have ht := projectiveLineRelativeTrace_of_fibreClass K ρ h m hζ hu hm hmA hmΩ
    b (res v G 2 x) hg
  rw [hx] at ht
  have hε : Ψ.sheafFiber.map ε.hom y = b := by
    change (Ψ.sheafFiber.mapIso ε).hom ((Ψ.sheafFiber.mapIso ε).inv b) = b
    exact ConcreteCategory.congr_hom (Ψ.sheafFiber.mapIso ε).inv_hom_id b
  have hdeg := relativeCurveTransferClass_degree ρ v m hζ hu hmΩ j' p' z'
  change Ψ.sheafFiber.map
    (ε.hom ≫ projectiveLineRelativeTrace K m hζ hu hm hmA) y = _
  rw [Ψ.sheafFiber.map_comp, ConcreteCategory.comp_apply, hε]
  exact ht.trans (congrArg (fun a : ZMod m => constGerm (q ≫ s) (ZN.{0} m) ⟨a⟩) hdeg)

end WeilConjectures.PoincareDuality.TraceFK
end

end
