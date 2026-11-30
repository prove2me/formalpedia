-- Prove2me | Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:49:55.893975+00:00
-- url     : https://prove2.me/theorems/2320fe46-8c10-4c28-8df5-b7b71fef7467
-- title:
--   Action
-- statement:
--   Definitions and structural lemmas for Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap


set_option autoImplicit false
noncomputable section
open Ideal
namespace Reformulated.AutPerF
universe u
@[reducible] def actionOf {G B : Type*} [Monoid G] [CommRing B] (f : G → B →+* B)
    (h1 : ∀ x, f 1 x = x) (hmul : ∀ g h x, f (g * h) x = f g (f h x)) : MulSemiringAction G B where
  smul g x := f g x
  one_smul := h1
  mul_smul := hmul
  smul_zero g := map_zero (f g)
  smul_add g := map_add (f g)
  smul_one g := map_one (f g)
  smul_mul g := map_mul (f g)
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
theorem toRingHom_one : MulSemiringAction.toRingHom G R 1 = RingHom.id R := by ext; simp
theorem toRingHom_mul (g h : G) : MulSemiringAction.toRingHom G R (g * h) =
    (MulSemiringAction.toRingHom G R g).comp (MulSemiringAction.toRingHom G R h) := by
  ext; simp [mul_smul]
theorem toRingHom_injective (g : G) : Function.Injective (MulSemiringAction.toRingHom G R g) :=
  MulAction.injective g
variable [Fact ¬IsUnit (p : R)]
instance Tilt.mulSemiringAction : MulSemiringAction G (Tilt p R) :=
  actionOf (fun g => Tilt.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using Tilt.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (Tilt.map_map _ _ x).symm)
theorem Tilt.smul_def (g : G) (x : Tilt p R) :
    g • x = Tilt.map p (MulSemiringAction.toRingHom G R g) x := rfl
instance Ainf.mulSemiringAction : MulSemiringAction G (Ainf p R) :=
  actionOf (fun g => Ainf.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using Ainf.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (Ainf.map_map _ _ x).symm)
theorem Ainf.smul_def (g : G) (x : Ainf p R) :
    g • x = Ainf.map p (MulSemiringAction.toRingHom G R g) x := rfl
instance AinfInv.mulSemiringAction : MulSemiringAction G (AinfInv p R) :=
  actionOf (fun g => AinfInv.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using AinfInv.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (AinfInv.map_map _ _ x).symm)
theorem AinfInv.smul_def (g : G) (x : AinfInv p R) :
    g • x = AinfInv.map p (MulSemiringAction.toRingHom G R g) x := rfl
variable [IsAdicComplete (span {(p : R)}) R]
instance BdRPlus.mulSemiringAction : MulSemiringAction G (BdRPlus p R) :=
  actionOf (fun g => BdRPlus.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using BdRPlus.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (BdRPlus.map_map _ _ x).symm)
theorem BdRPlus.smul_def (g : G) (x : BdRPlus p R) :
    g • x = BdRPlus.map p (MulSemiringAction.toRingHom G R g) x := rfl
instance Acris.mulSemiringAction : MulSemiringAction G (Acris p R) :=
  actionOf (fun g => Acris.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using Acris.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (Acris.map_map _ _ x).symm)
theorem Acris.smul_def (g : G) (x : Acris p R) :
    g • x = Acris.map p (MulSemiringAction.toRingHom G R g) x := rfl
instance BcrisPlus.mulSemiringAction : MulSemiringAction G (BcrisPlus p R) :=
  actionOf (fun g => BcrisPlus.map p (MulSemiringAction.toRingHom G R g))
    (fun x => by simpa only [toRingHom_one] using BcrisPlus.map_id x)
    (fun g h x => by simpa only [toRingHom_mul] using (BcrisPlus.map_map _ _ x).symm)
theorem BcrisPlus.smul_def (g : G) (x : BcrisPlus p R) :
    g • x = BcrisPlus.map p (MulSemiringAction.toRingHom G R g) x := rfl
instance Bcris.mulSemiringAction : MulSemiringAction G (Bcris p R) :=
  actionOf (fun g => Bcris.map p (MulSemiringAction.toRingHom G R g) (toRingHom_injective g))
    (fun x => by
      rw [Bcris.map_congr _ Function.injective_id toRingHom_one, Bcris.map_id])
    (fun g h x => by
      have hi := (toRingHom_injective (R := R) g).comp (toRingHom_injective h)
      rw [Bcris.map_map _ _ _ _ hi, Bcris.map_congr _ hi (toRingHom_mul g h)])
theorem Bcris.smul_def (g : G) (x : Bcris p R) :
    g • x = Bcris.map p (MulSemiringAction.toRingHom G R g) (toRingHom_injective g) x := rfl
instance Bst.mulSemiringAction : MulSemiringAction G (Bst p R) :=
  actionOf (fun g => Bst.map p (MulSemiringAction.toRingHom G R g) (toRingHom_injective g))
    (fun x => by
      rw [Bst.map_congr _ Function.injective_id toRingHom_one, Bst.map_id])
    (fun g h x => by
      have hi := (toRingHom_injective (R := R) g).comp (toRingHom_injective h)
      rw [Bst.map_map _ _ _ _ hi, Bst.map_congr _ hi (toRingHom_mul g h)])
theorem Bst.smul_def (g : G) (x : Bst p R) :
    g • x = Bst.map p (MulSemiringAction.toRingHom G R g) (toRingHom_injective g) x := rfl
instance BdR.mulSemiringAction : MulSemiringAction G (BdR p R) :=
  actionOf (fun g => (BdR.map p (MulSemiringAction.toRingEquiv G R g)).toRingHom)
    (fun x => by
      have : MulSemiringAction.toRingEquiv G R 1 = RingEquiv.refl R := by ext; simp
      simp [this])
    (fun g h x => by
      have : MulSemiringAction.toRingEquiv G R (g * h) =
          (MulSemiringAction.toRingEquiv G R h).trans (MulSemiringAction.toRingEquiv G R g) := by
        ext; simp [mul_smul]
      simp [this, BdR.map_map])
theorem BdR.smul_def (g : G) (x : BdR p R) :
    g • x = BdR.map p (MulSemiringAction.toRingEquiv G R g) x := rfl
instance tateModule.smul : SMul G (tateModule p R) :=
  ⟨fun g η => tateModule.map p (MulSemiringAction.toRingHom G R g) η⟩
instance PFlat.smul : SMul G (PFlat p R) :=
  ⟨fun g ϖ => PFlat.map p (MulSemiringAction.toRingHom G R g) ϖ⟩
theorem smulCommClass_of_fixed {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    [MulSemiringAction G B] (h : ∀ (g : G) (a : K), g • algebraMap K B a = algebraMap K B a) :
    SMulCommClass G K B :=
  ⟨fun g a x => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h]⟩
omit [IsAdicComplete (span {(p : R)}) R] in
instance : SMulCommClass G ℤ_[p] (Ainf p R) :=
  smulCommClass_of_fixed fun _ a => Ainf.map_algebraMap _ a
instance : SMulCommClass G ℤ_[p] (Acris p R) :=
  smulCommClass_of_fixed fun _ a => Acris.map_algebraMap_padicInt _ a
instance : SMulCommClass G ℚ_[p] (BdRPlus p R) :=
  smulCommClass_of_fixed fun _ a => BdRPlus.map_algebraMap_padic _ a
instance : SMulCommClass G ℚ_[p] (BdR p R) :=
  smulCommClass_of_fixed fun _ a => BdR.map_algebraMap_padic _ a
instance : SMulCommClass G ℚ_[p] (BcrisPlus p R) :=
  smulCommClass_of_fixed fun _ a => BcrisPlus.map_algebraMap_padic _ a
instance : SMulCommClass G ℚ_[p] (Bcris p R) :=
  smulCommClass_of_fixed fun _ a => Bcris.map_algebraMap_padic _ _ a
instance : SMulCommClass G ℚ_[p] (Bst p R) :=
  smulCommClass_of_fixed fun _ a => Bst.map_algebraMap_padic _ _ a
end Reformulated.AutPerF


