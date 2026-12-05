-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.shriekCartesian_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:40.475169+00:00
-- url     : https://prove2.me/submissions/77d9ef51-8edc-4b6e-add9-bf7bf0d51a03

import Mathlib
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.shriekCartesian_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_conjugate_inv :
    conjugateEquiv ((shriekAdj j).comp (adj i)) ((adj u).comp (shriekAdj j'))
      (shriekCartesianIso j i u j' h).inv =
    (restrCartesianPushforwardIso j i u j' h).hom := by
  let a := (shriekAdj j).comp (adj i)
  let b := (adj u).comp (shriekAdj j')
  let e := restrCartesianPushforwardIso j i u j' h
  let c := a.leftAdjointUniq (b.ofNatIsoRight e.symm)
  have hc : conjugateEquiv b a c.hom = e.inv :=
    conj_leftAdjointUniq_ofNatIsoRight a b e.symm
  have he : conjugateEquiv a b c.inv ≫ e.inv = 𝟙 _ := by
    rw [← hc, conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]
  change conjugateEquiv a b c.inv = e.hom
  apply (cancel_mono e.inv).1
  exact he.trans e.hom_inv_id.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_mate_inv :
    (mateEquiv (shriekAdj j) (shriekAdj j') (shriekCartesianIso j i u j' h).inv).natTrans =
      restrCartesianMate j i u j' h := by
  let C := (shriekCartesianIso j i u j' h).inv
  let α : TwoSquare (PB u) (shriek j) (shriek j') (PB i) := C
  let m := mateEquiv (G := restr j) (H := restr j') (adj i) (adj u)
  let β := mateEquiv (shriekAdj j) (shriekAdj j') α
  let R := (restrCartesianPushforwardIso j i u j' h).hom
  have hm : (m β).natTrans = R :=
    (iterated_mateEquiv_conjugateEquiv (shriekAdj j) (shriekAdj j') (adj u) (adj i) α).trans
      (shriekCartesian_conjugate_inv j i u j' h)
  have he : m β = (show TwoSquare (PF i) (restr j') (restr j) (PF u) from R) :=
    (TwoSquare.equivNatTrans _ _ _ _).injective hm
  exact congrArg (fun q ↦ q.natTrans) ((m.apply_eq_iff_eq_symm_apply).1 he)

set_option backward.isDefEq.respectTransparency.types false in

/-- Counits of extension by zero along a cartesian square -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf P) :
    (shriekCartesianIso j i u j' h).hom.app ((restr j).obj G) ≫
      (shriek j').map ((restrCartesianMate j i u j' h).app G) ≫
      (shriekAdj j').counit.app ((PB i).obj G) =
    (PB i).map ((shriekAdj j).counit.app G) := by
  let c := (shriekCartesianIso j i u j' h).app ((restr j).obj G)
  have hc :
      (shriek j').map ((restrCartesianMate j i u j' h).app G) ≫
          (shriekAdj j').counit.app ((PB i).obj G) =
        c.inv ≫ (PB i).map ((shriekAdj j).counit.app G) := by
    have e := mateEquiv_counit (shriekAdj j) (shriekAdj j')
      (shriekCartesianIso j i u j' h).inv G
    change _ ≫ _ = _ at e
    rw [← shriekCartesian_mate_inv j i u j' h]
    exact e
  change c.hom ≫ _ = _
  rw [hc, c.hom_inv_id_assoc]

end WeilConjectures.Etale.TraceFlat
end

end
