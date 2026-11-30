-- Prove2me | Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:28.209072+00:00
-- url     : https://prove2.me/theorems/b8e235e6-4f20-5bd3-bd2c-dba9190970cc
-- title:
--   Leaf Disc Pf
-- statement:
--   Definitions and structural lemmas for Leaf Disc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
namespace LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]
abbrev Ch (P : PSh) : Cx R := (chains R).obj (disc.obj P)
abbrev S0 (P : PSh) : Cx R := (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj ((free R).obj P)
def e0 (P : PSh) : (Ch R P).X 0 ≅ (free R).obj P := chainsXIso R (disc.obj P) 0
def ι (P : PSh) : S0 R P ⟶ Ch R P :=
  mkHomFromSingle (e0 R P).inv (by
    rintro k rfl
    apply IsZero.eq_of_tgt
    exact HomologicalComplex.isZero_extend_X _ _ _ (fun i => by
      change -(i:ℤ) ≠ 1; omega))
theorem d_zero (P : PSh) : (Ch R P).d (-1) 0 = 0 := by
  have h1 : (ComplexShape.embeddingDownNat).f 1 = (-1 : ℤ) := rfl
  have h0 : (ComplexShape.embeddingDownNat).f 0 = (0 : ℤ) := rfl
  change (((chainsN R).obj (disc.obj P)).extend _).d (-1) 0 = 0
  rw [HomologicalComplex.extend_d_eq _ _ h1 h0]
  have : ((chainsN R).obj (disc.obj P)).d 1 0 = 0 := by
    change (AlgebraicTopology.AlternatingFaceMapComplex.obj _).d (0+1) 0 = 0
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.isValue, pow_zero, pow_one, one_smul, neg_smul, one_zsmul, neg_one_zsmul]
    exact add_neg_cancel _
  rw [this]; simp
def π (P : PSh) : Ch R P ⟶ S0 R P :=
  mkHomToSingle (e0 R P).hom (by
    intro i hi
    obtain rfl : i = -1 := by simp at hi; omega
    rw [d_zero]; simp)
end LateralTheory.E.LeafDiscPf


