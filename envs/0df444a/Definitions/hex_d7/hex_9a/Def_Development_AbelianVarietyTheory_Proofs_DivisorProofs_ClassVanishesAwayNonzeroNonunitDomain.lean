-- Prove2me | Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:20:38.119612+00:00
-- url     : https://prove2.me/theorems/d79a1b46-1fb9-5433-a10e-27adc0eb1244
-- title:
--   Class Vanishes Away Nonzero Nonunit Domain
-- statement:
--   Definitions and structural lemmas for Class Vanishes Away Nonzero Nonunit Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomain.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
namespace GlobalTheory.EtC.FracAway
variable (B : Type) [CommRing B] [IsDomain B]
structure Idx where

  val : B
  ne : val ≠ 0
instance : Preorder (Idx B) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans
instance : IsDirected (Idx B) (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.val * b.val, mul_ne_zero a.ne b.ne⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩⟩
instance : Nonempty (Idx B) := ⟨⟨1, one_ne_zero⟩⟩
variable {B}
theorem isUnit_of_dvd {a b : B} (h : a ∣ b) : IsUnit (algebraMap B (Localization.Away b) a) :=
  isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit b)
def tr {a b : B} (h : a ∣ b) : Localization.Away a →+* Localization.Away b :=
  Localization.awayLift (algebraMap B _) a (isUnit_of_dvd h)
theorem tr_comp {a b : B} (h : a ∣ b) : (tr h).comp (algebraMap B _) = algebraMap B _ :=
  IsLocalization.Away.lift_comp a (isUnit_of_dvd h)
theorem away_ext {a : B} {R : Type} [CommRing R] {f g : Localization.Away a →+* R}
    (h : f.comp (algebraMap B _) = g.comp (algebraMap B _)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers a) h
variable (B) in

def diag : Idx B ⥤ CommRingCat.{0} where
  obj a := CommRingCat.of (Localization.Away a.val)
  map {a b} h := CommRingCat.ofHom (tr (leOfHom h : a.val ∣ b.val))
  map_id a := by
    ext1
    refine away_ext ?_
    simp [tr_comp]
  map_comp {a b c} f g := by
    ext1
    refine away_ext ?_
    simp [RingHom.comp_assoc, tr_comp]
def toFrac (a : Idx B) : Localization.Away a.val →+* FractionRing B :=
  Localization.awayLift (algebraMap B _) a.val
    (IsLocalization.map_units (FractionRing B) (⟨a.val, mem_nonZeroDivisors_of_ne_zero a.ne⟩ : nonZeroDivisors B))
theorem toFrac_comp (a : Idx B) : (toFrac a).comp (algebraMap B _) = algebraMap B (FractionRing B) :=
  IsLocalization.Away.lift_comp a.val
    (IsLocalization.map_units (FractionRing B) (⟨a.val, mem_nonZeroDivisors_of_ne_zero a.ne⟩ : nonZeroDivisors B))
variable (B) in

def cocone : Cocone (diag B) where
  pt := CommRingCat.of (FractionRing B)
  ι :=
    { app := fun a => CommRingCat.ofHom (toFrac a)
      naturality := fun a b h => by
        ext1
        refine away_ext ?_
        simp [diag, RingHom.comp_assoc, tr_comp, toFrac_comp] }
def idx1 : Idx B := ⟨1, one_ne_zero⟩
theorem desc_unit (s : Cocone (diag B)) (y : nonZeroDivisors B) :
    IsUnit (((s.ι.app idx1).hom.comp (algebraMap B (Localization.Away (1 : B)))) y) := by
  let b : Idx B := ⟨y.1, nonZeroDivisors.ne_zero y.2⟩
  have hw := s.w (homOfLE (show (idx1 : Idx B) ≤ b from one_dvd _))
  rw [← hw]
  change IsUnit ((s.ι.app b).hom ((tr (one_dvd y.1)) (algebraMap B _ y.1)))
  rw [← RingHom.comp_apply (tr _), tr_comp]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y.1) y.1).map (s.ι.app b).hom
variable (B) in

def isColim : IsColimit (cocone B) where
  desc s := CommRingCat.ofHom (IsLocalization.lift (M := nonZeroDivisors B) (S := FractionRing B) (desc_unit s))
  fac s a := by
    have hw := s.w (homOfLE (show (idx1 : Idx B) ≤ a from one_dvd _))
    ext1
    change (IsLocalization.lift (M := nonZeroDivisors B) (S := FractionRing B) (desc_unit s)).comp (toFrac a) = (s.ι.app a).hom
    refine away_ext ?_
    rw [RingHom.comp_assoc, toFrac_comp, IsLocalization.lift_comp, ← hw]
    ext b
    exact congrArg (s.ι.app a).hom (DFunLike.congr_fun (tr_comp (one_dvd a.val)) b)
  uniq s m hm := by
    ext1
    change m.hom = IsLocalization.lift (M := nonZeroDivisors B) (S := FractionRing B) (desc_unit s)
    refine IsLocalization.ringHom_ext (S := FractionRing B) (nonZeroDivisors B) ?_
    rw [IsLocalization.lift_comp, ← hm idx1]
    ext b
    exact congrArg m.hom (DFunLike.congr_fun (toFrac_comp idx1) b).symm
end GlobalTheory.EtC.FracAway


