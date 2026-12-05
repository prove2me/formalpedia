-- Prove2me | solution 1 for WeilConjectures.Etale.ug_L5
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:35.105621+00:00
-- url     : https://prove2.me/submissions/ab8afb8a-c6f4-4ca7-a50e-7d447e7b9769

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Theorems.hex_4f.hex_42.Thm_WeilConjectures_Etale_pushforwardIso_unit_const
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ug_L5`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

private theorem ugc_unit (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (π : X ⟶ S) (ν : ℕ) :
    (smallEtalePullbackPushforwardAdjunction π).unit.app ((CurveTr.Dsh ℓ S).obj ν) =
      (smallEtalePullbackPushforwardAdjunction π).unit.app (const S ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem ugc_pc (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (a : S ⟶ X) (b : X ⟶ S) (ν : ℕ) :
    (PC a b).hom.app ((CurveTr.Dsh ℓ S).obj ν) = (PC a b).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem ugc_pfid (ℓ : ℕ) [Fact ℓ.Prime] (S : Scheme.{0}) (ν : ℕ) :
    (smallEtalePushforwardId S).hom.app ((CurveTr.Dsh ℓ S).obj ν) = (smallEtalePushforwardId S).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem ugc_clopen (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (a : S ⟶ X) [IsOpenImmersion a]
    [IsClosedImmersion a] (ν : ℕ) :
    (ShriekFin.clopenIso a).hom.app ((CurveTr.Dsh ℓ S).obj ν) = (ShriekFin.clopenIso a).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) := rfl

private theorem ugc_eq (ℓ : ℕ) [Fact ℓ.Prime] {S : Scheme.{0}} {f g : S ⟶ S} (h : f = g) (ν : ℕ) :
    eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ S).obj ν)) h) = eqToHom (congrArg (fun f => (PF f).obj (const S ((CurveTr.Lseq ℓ).obj ν))) h) := rfl

private theorem ugc_const (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (e : S ≅ X) (ν : ℕ) :
    (shriekIsoOfIso e).inv.app ((Const S).obj ((CurveTr.Lseq ℓ).obj ν)) = (shriekIsoOfIso e).inv.app (const S ((CurveTr.Lseq ℓ).obj ν)) :=
  eq_of_heq (congr_arg_heq (fun Y => (shriekIsoOfIso e).inv.app Y) (rfl : (Const S).obj ((CurveTr.Lseq ℓ).obj ν) = const S ((CurveTr.Lseq ℓ).obj ν)))

private theorem ugc_cI (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (π : X ⟶ S) (ν : ℕ) :
    (constIso π ((CurveTr.Lseq ℓ).obj ν)).inv = (smallEtalePullbackConstantIso π).inv.app ((CurveTr.Lseq ℓ).obj ν) := rfl

/-- A composite of canonical identifications along an isomorphism and its section is the identity -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (e : S ≅ X) (π : X ⟶ S)
    (hπ : e.hom ≫ π = 𝟙 S) (ν : ℕ) :
    (PF π).map (((smallEtalePullbackConstantIso e.inv).inv.app ((CurveTr.Lseq ℓ).obj ν) ≫ (shriekIsoOfIso e).inv.app ((Const S).obj ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app ((CurveTr.Dsh ℓ S).obj ν)) ≫ (PC e.hom π).hom.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ S).obj ν)) hπ) ≫ (smallEtalePushforwardId S).hom.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      (smallEtalePullbackPushforwardAdjunction π).unit.app ((CurveTr.Dsh ℓ S).obj ν) ≫ (PF π).map (constIso π ((CurveTr.Lseq ℓ).obj ν)).hom = 𝟙 _ := by
  obtain rfl : π = e.inv := by rw [← cancel_epi e.hom, hπ, e.hom_inv_id]
  obtain rfl : hπ = e.hom_inv_id := rfl
  rw [ugc_const ℓ e ν, ugc_clopen ℓ e.hom ν, ugc_pc ℓ e.hom e.inv ν, ugc_eq ℓ e.hom_inv_id ν, ugc_pfid ℓ S ν, ugc_unit ℓ e.inv ν]
  rw [← ugc_cI ℓ e.inv ν]
  have hui := pushforwardIso_unit_const e ((CurveTr.Lseq ℓ).obj ν)
  simp only [Iso.trans_inv, Iso.app_inv] at hui
  have hAB : ((smallEtalePullbackPushforwardAdjunction e.inv).unit.app (const S ((CurveTr.Lseq ℓ).obj ν)) ≫ (PF e.inv).map (constIso e.inv ((CurveTr.Lseq ℓ).obj ν)).hom) ≫ (PF e.inv).map (((constIso e.inv ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (shriekIsoOfIso e).inv.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫
      (PC e.hom e.inv).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) ≫ eqToHom (congrArg (fun f => (PF f).obj (const S ((CurveTr.Lseq ℓ).obj ν))) e.hom_inv_id) ≫
      (smallEtalePushforwardId S).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) = 𝟙 _ := by
    have h2 := hui
    simp only [Category.assoc, Functor.map_comp] at h2 ⊢
    exact h2
  have : IsIso ((PF e.inv).map (((constIso e.inv ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (shriekIsoOfIso e).inv.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫
      (PC e.hom e.inv).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) ≫ eqToHom (congrArg (fun f => (PF f).obj (const S ((CurveTr.Lseq ℓ).obj ν))) e.hom_inv_id) ≫
      (smallEtalePushforwardId S).hom.app (const S ((CurveTr.Lseq ℓ).obj ν))) := by infer_instance
  have hA := IsIso.eq_inv_of_inv_hom_id hAB
  have key : ((PF e.inv).map (((constIso e.inv ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (shriekIsoOfIso e).inv.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫
      (PC e.hom e.inv).hom.app (const S ((CurveTr.Lseq ℓ).obj ν)) ≫ eqToHom (congrArg (fun f => (PF f).obj (const S ((CurveTr.Lseq ℓ).obj ν))) e.hom_inv_id) ≫
      (smallEtalePushforwardId S).hom.app (const S ((CurveTr.Lseq ℓ).obj ν))) ≫ ((smallEtalePullbackPushforwardAdjunction e.inv).unit.app (const S ((CurveTr.Lseq ℓ).obj ν)) ≫ (PF e.inv).map (constIso e.inv ((CurveTr.Lseq ℓ).obj ν)).hom) = 𝟙 _ := by rw [hA, IsIso.hom_inv_id]
  simp only [Category.assoc] at key ⊢
  exact key

end WeilConjectures.Etale
end

end
