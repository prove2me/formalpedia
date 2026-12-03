-- Prove2me | Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ChaseBPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T20:38:05.016262+00:00
-- url     : https://prove2.me/theorems/00e1556d-e99c-5148-b1a9-fd3d89522b20
-- title:
--   Chase BPf
-- statement:
--   Definitions and structural lemmas for Chase BPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
namespace LateralTheory.E.ChaseBPf
attribute [reassoc] rL_ι rD_ι
theorem pbInf {Y : Scheme.{0}} (A B C : Y.Opens) (hA : C ≤ A) (hB : C ≤ B) (hC : C = A ⊓ B) :
    IsPullback (Y.homOfLE hA) (Y.homOfLE hB) A.ι B.ι := by
  subst hC; exact isPullback_opens_inf A B
variable {J : Type} [SmallCategory J]
theorem lv_inf (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k : J}
    (f : k ⟶ j0) : lv D e (U ⊓ V) f = lv D e U f ⊓ lv D e V f := Scheme.Hom.preimage_inf _
theorem lm_inf {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) :
    lm c e (U ⊓ V) = lm c e U ⊓ lm c e V := Scheme.Hom.preimage_inf _
def kv (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k : J} (f : k ⟶ j0) :
    (lv D e (U ⊓ V) f).toScheme ≅ pullback (lv D e U f).ι (lv D e V f).ι :=
  (pbInf _ _ _ ((lv_inf D e U V f).le.trans inf_le_left) ((lv_inf D e U V f).le.trans inf_le_right)
    (lv_inf D e U V f)).isoPullback
def km {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) :
    (lm c e (U ⊓ V)).toScheme ≅ pullback (lm c e U).ι (lm c e V).ι :=
  (pbInf _ _ _ ((lm_inf c e U V).le.trans inf_le_left) ((lm_inf c e U V).le.trans inf_le_right)
    (lm_inf c e U V)).isoPullback
def pm (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k l : J} (f : k ⟶ j0)
    (g : l ⟶ k) : pullback (lv D e U (g ≫ f)).ι (lv D e V (g ≫ f)).ι ⟶ pullback (lv D e U f).ι (lv D e V f).ι :=
  pullback.map _ _ _ _ (rD D e U f g) (rD D e V f g) (D.map g) (rD_ι D e U f g).symm (rD_ι D e V f g).symm
def pL {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k : J}
    (f : k ⟶ j0) : pullback (lm c e U).ι (lm c e V).ι ⟶ pullback (lv D e U f).ι (lv D e V f).ι :=
  pullback.map _ _ _ _ (rL c e U f) (rL c e V f) (c.π.app k) (rL_ι c e U f).symm (rL_ι c e V f).symm
end LateralTheory.E.ChaseBPf


