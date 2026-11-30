-- Prove2me | Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:57:57.927451+00:00
-- url     : https://prove2.me/theorems/78a2e5a5-2c83-5de6-8358-949adb1a5bb0
-- title:
--   Twhopf Sec
-- statement:
--   Definitions and structural lemmas for Twhopf Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwhopfSec.lean

import Mathlib
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_apply
import Theorems.hex_b8.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_structHom
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_apply
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_ed.hex_91.Thm_PositivityTheory_HtPt_Unc_top_le_of_le
import Theorems.hex_e4.hex_c5.Thm_PositivityTheory_HtPt_Unc_valAt_restrict
import Theorems.hex_27.hex_fa.Thm_PositivityTheory_HtPt_Unc_valHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.HtPt.Twhopf
theorem valAt_restrict {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X) {U V : X.Opens}
    (i : V ⟶ U) (hV : ⊤ ≤ x ⁻¹ᵁ V) (hU : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)) :
    valAt x V hV ((X.presheaf.map i.op).hom s) = valAt x U hU s :=
  congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (φ.hom s)) (x.map_appLE hV i.op)
theorem top_le_of_le {Y X : Scheme.{0}} (x : Y ⟶ X) {U V : X.Opens} (i : V ≤ U) (hV : ⊤ ≤ x ⁻¹ᵁ V) :
    ⊤ ≤ x ⁻¹ᵁ U := fun _ hz => i (hV hz)
section ops
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
theorem regularAt_const (r : R) (g : Γ.G.left) : Γ.RegularAt (fun _ => algebraMap R _ r) g :=
  ⟨⊤, trivial, RegDenom.structHom Γ.G.hom ⊤ r, fun t h =>
    RegDenom.valHom_structHom Γ.G.hom _ _ (Over.w (Γ.pt t)) ⊤ h r⟩
theorem regularAt_add_mul {f f' : T → FractionRing R} {g : Γ.G.left} (h : Γ.RegularAt f g)
    (h' : Γ.RegularAt f' g) :
    Γ.RegularAt (fun t => f t + f' t) g ∧ Γ.RegularAt (fun t => f t * f' t) g := by
  obtain ⟨U, hU, s, hs⟩ := h
  obtain ⟨V, hV, s', hs'⟩ := h'
  let a := (Γ.G.left.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom s
  let b := (Γ.G.left.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom s'
  have ha : ∀ t h, valAt (Γ.pt t).left (U ⊓ V) h a = f t := fun t h =>
    (valAt_restrict _ _ h (top_le_of_le _ inf_le_left h) _).trans (hs t _)
  have hb : ∀ t h, valAt (Γ.pt t).left (U ⊓ V) h b = f' t := fun t h =>
    (valAt_restrict _ _ h (top_le_of_le _ inf_le_right h) _).trans (hs' t _)
  refine ⟨⟨U ⊓ V, ⟨hU, hV⟩, a + b, fun t h => ?_⟩, ⟨U ⊓ V, ⟨hU, hV⟩, a * b, fun t h => ?_⟩⟩
  · rw [← SubOrder.valHom_apply, map_add, SubOrder.valHom_apply, SubOrder.valHom_apply, ha, hb]
  · rw [← SubOrder.valHom_apply, map_mul, SubOrder.valHom_apply, SubOrder.valHom_apply, ha, hb]
def btSub (U : Γ.G.left.Opens) : Subalgebra R (T → R) where
  carrier := Γ.btSet U
  mul_mem' hf hf' t g hg := by
    simpa only [Pi.mul_apply, map_mul] using (regularAt_add_mul Γ (hf t g hg) (hf' t g hg)).2
  add_mem' hf hf' t g hg := by
    simpa only [Pi.add_apply, map_add] using (regularAt_add_mul Γ (hf t g hg) (hf' t g hg)).1
  algebraMap_mem' r _ g _ := regularAt_const Γ r g
end ops
end PositivityTheory.HtPt.Twhopf


