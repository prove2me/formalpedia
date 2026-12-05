-- Prove2me | Definitions.hex_6f.hex_e5.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:50:42.698135+00:00
-- url     : https://prove2.me/theorems/6fe56913-cb3c-5d6d-b4ee-0d4a92b6d0ab
-- title:
--   Terms of the total Godement resolution are acyclic
-- statement:
--   Finite direct sums of acyclic sheaves are acyclic; the terms of the total Godement resolution of a bounded-below complex are acyclic, also for complexes of $\mathbb Z/n$-module sheaves, and it is bounded below; `nativeSheafTotalPlus`: it as a bounded-below complex, which computes derived global sections.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_9c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
import Definitions.hex_1b.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSheafTotal
import Definitions.hex_70.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
import Definitions.hex_c0.hex_2d.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiniteDiagonal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Terms of the total Godement resolution are acyclic -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Abelian WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

theorem gammaAcyclic_finiteBiproduct {J : Type} [Fintype J]
    (F : J → SmallEtaleAbelianSheaf X)
    (hF : ∀ j, IsExtAcyclic (Godement.integralSheaf X) (F j)) :
    IsExtAcyclic (Godement.integralSheaf X) (⨁ F) := by
  intro q
  let e := Ext.addEquivBiproduct (Godement.integralSheaf X) (biproduct.isBilimit F) (q + 1)
  exact ⟨fun u v => e.injective (funext fun j => (hF j q).elim _ _)⟩

theorem sheafTotalResolution_acyclic
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] (q : ℤ) :
    IsExtAcyclic (Godement.integralSheaf X) ((sheafTotalResolution X K).X q) := by
  let B := (sheafBicomplexFunctor X).obj K
  have h (d : ActiveDiagonal a 0 q) :
      IsExtAcyclic (Godement.integralSheaf X) (activeDiagonalFamily B a 0 q d) :=
    Godement.Normalized.extended_acyclic X (K.X d.val.1) d.val.2
  exact (gammaAcyclic_finiteBiproduct X _ h).of_iso
    (totalFiniteDiagonalIso B a 0 q (sheafBicomplex_vanish X K a)).symm

variable (n : ℕ)

theorem nativeSheafTotal_underlying_acyclic (K : Category X n)
    (a : ℤ) [K.obj.IsStrictlyGE a] (q : ℤ) :
    IsExtAcyclic (Godement.integralSheaf X)
      ((forgetFunctor X n).obj ((nativeSheafTotal X n K).X q)) :=
  (sheafTotalResolution_acyclic X K.obj a q).of_iso
    (HomologicalComplex.Hom.isoApp (nativeSheafTotalForgetIso X n K) q).symm

theorem nativeSheafTotal_strictlyGE (K : Category X n)
    (a : ℤ) [K.obj.IsStrictlyGE a] : (nativeSheafTotal X n K).IsStrictlyGE a := by
  letI := sheafTotalResolution_strictlyGE X K.obj a
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  have hz := ((sheafTotalResolution X K.obj).isZero_of_isStrictlyGE a q hq).of_iso
    (HomologicalComplex.Hom.isoApp (nativeSheafTotalForgetIso X n K) q).symm
  rw [IsZero.iff_id_eq_zero]
  apply (forgetFunctor X n).map_injective
  rw [(forgetFunctor X n).map_id, (forgetFunctor X n).map_zero]
  exact hz.eq_of_src _ _

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The total Godement resolution as a bounded-below complex. -/
def nativeSheafTotalPlus (K : Category X n) (a : ℤ) [K.obj.IsStrictlyGE a] :
    CochainComplex.Plus (Sheaves X n) :=
  ⟨nativeSheafTotal X n K, a, nativeSheafTotal_strictlyGE X n K a⟩

theorem nativeSheafTotal_derivedUnit_isIso (K : Category X n)
    (a : ℤ) [K.obj.IsStrictlyGE a] :
    IsIso ((nativeSections X n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (nativeSheafTotalPlus X n K a))) := by
  letI : CochainComplex.IsStrictlyGE (nativeSheafTotalPlus X n K a).obj a :=
    nativeSheafTotal_strictlyGE X n K a
  exact nativeSections_unit_isIso_of_underlying_acyclic X n
    (nativeSheafTotalPlus X n K a) a (nativeSheafTotal_underlying_acyclic X n K a)

end WeilConjectures.CurveTrace.CoefficientComplex


