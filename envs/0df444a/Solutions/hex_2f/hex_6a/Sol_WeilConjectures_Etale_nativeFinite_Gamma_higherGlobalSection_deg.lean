-- Prove2me | solution 1 for WeilConjectures.Etale.nativeFinite_Gamma_higherGlobalSection_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:41.572794+00:00
-- url     : https://prove2.me/submissions/455cedcd-48e4-47a5-a7b0-a5d06762e1d6

import Mathlib
import Definitions.hex_37.hex_53.Def_WeilConjectures_Etale_NativeFiniteGammaHigherGlobalSectionDegDefs
import Theorems.hex_40.hex_d8.Thm_WeilConjectures_PoincareDuality_TraceFK_HFiniteEquiv_symm_extMk
import Theorems.hex_26.hex_64.Thm_WeilConjectures_PoincareDuality_TraceFK_higherGlobalSection_extMk_cocycle
import Theorems.hex_59.hex_69.Thm_WeilConjectures_Etale_nativeFinite_Gamma_cocycle_action_deg

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaCocycle WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaGlobalSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeFinite_Gamma_higherGlobalSection_deg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

universe u v w

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Reading $\Gamma$ on global section classes in degree $n+1$ -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ) (z : F.H (n + 1)) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let δ := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H (n + 1)).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G (n + 1)).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap δ.hom ((n + 1 : ℕ) : ℤ) ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    Γ.hom.app (op (topEtale S))
      ((higherDirectImageIsoHomology (p ≫ q) R n).hom.hom.app (op (topEtale S))
        (higherGlobalSection (p ≫ q) (n + 1) (extPrecompIso eP F (n + 1) z))) =
    (higherDirectImageIsoHomology q J n).hom.hom.app (op (topEtale S))
      (higherGlobalSection q (n + 1)
        (extPrecompIso eQ (Pp.obj F) (n + 1) ((HFiniteEquiv p F (n + 1)).symm z))) := by
  intro Pp G H LR J d γ δ tH tG Γ eP eQ
  obtain ⟨c, hc, rfl⟩ := R.extMk_surjective z (n + 2) rfl
  let v : const Q (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ J.cocomplex.X (n + 1) :=
    betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
  have hv : v ≫ J.cocomplex.d (n + 1) (n + 2) = 0 := by
    change (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
      Pp.map (R.cocomplex.d (n + 1) (n + 2)) = 0
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
      Functor.map_zero, comp_zero]
  have hf := HFiniteEquiv_symm_extMk p R c (n + 2) rfl hc
  change (HFiniteEquiv p F (n + 1)).symm (R.extMk c (n + 2) rfl hc) = J.extMk v (n + 2) rfl hv at hf
  let U := op (topEtale S)
  let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
    ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
  let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
    ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
  let cS := aP.hom ≫ eP.hom ≫ c
  have hcS : cS ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
    simp only [cS, Category.assoc, hc, comp_zero]
  let cT := aQ.hom ≫ eQ.hom ≫ v
  have hcT : cT ≫ J.cocomplex.d (n + 1) (n + 2) = 0 := by
    simp only [cT, Category.assoc, hv, comp_zero]
  let hP := higherDirectImageIsoHomology (p ≫ q) R n
  let hQ := higherDirectImageIsoHomology q J n
  have hs := higherGlobalSection_extMk_cocycle (p ≫ q) R n c hc
  change hP.hom.hom.app U
      (higherGlobalSection (p ≫ q) (n + 1) (extPrecompIso eP F (n + 1) (R.extMk c (n + 2) rfl hc))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R n cS hcS at hs
  have ht := higherGlobalSection_extMk_cocycle q J n v hv
  change hQ.hom.hom.app U
      (higherGlobalSection q (n + 1) (extPrecompIso eQ (Pp.obj F) (n + 1) (J.extMk v (n + 2) rfl hv))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J n cT hcT at ht
  have hΓc := nativeFinite_Gamma_cocycle_action_deg p q R n c hc
  change Γ.hom.app U
      (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R n cS hcS) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J n cT hcT at hΓc
  calc
    _ = Γ.hom.app U
        (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R n cS hcS) :=
      congrArg (Γ.hom.app U) hs
    _ = cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J n cT hcT := hΓc
    _ = hQ.hom.hom.app U
        (higherGlobalSection q (n + 1) (extPrecompIso eQ (Pp.obj F) (n + 1) (J.extMk v (n + 2) rfl hv))) := ht.symm
    _ = _ := congrArg
      (fun x ↦ hQ.hom.hom.app U
        (higherGlobalSection q (n + 1) (extPrecompIso eQ (Pp.obj F) (n + 1) x))) hf.symm

end WeilConjectures.Etale
end

end
