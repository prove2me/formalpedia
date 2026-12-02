-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.dcl_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:02:16.676413+00:00
-- url     : https://prove2.me/submissions/010f6ed4-2253-4191-ab07-5ae523cd2897

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_a5.hex_a1.Thm_GlobalTheory_EtC_HCElements_chains_X_isZero
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_EtC_discRep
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
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution (P : PSh) (m : ℤ) (w : H R (disc.obj P) F m) :
    ∃ (s : (free R).obj P ⟶ (res R F).X m) (hs : s ≫ (res R F).d m (m + 1) = 0), w = dcl P m s hs := by
  obtain ⟨α, rfl, hα⟩ := GlobalTheory.EtC.discRep R P (res R F) m w
  have e := Cochain.congr_v (Cocycle.δ_eq_zero α (m + 1)) (-((0 : ℕ) : ℤ)) (m + 1) (by simp)
  rw [δ_v m (m + 1) rfl _ _ _ _ m (-((0 : ℕ) : ℤ) + 1) (by simp) rfl,
    (chains_X_isZero R _ (-((0 : ℕ) : ℤ) + 1) (by simp)).eq_of_tgt (((chains R).obj (disc.obj P)).d _ _) 0] at e
  simp only [zero_comp, smul_zero, add_zero, Cochain.zero_v] at e
  refine ⟨(chainsXIso R (disc.obj P) 0).inv ≫ α.1.v (-((0 : ℕ) : ℤ)) m (by simp), by rw [Category.assoc, e, comp_zero], ?_⟩
  congr 1
  refine Cocycle.ext (Cochain.ext _ _ fun p' q' hpq => ?_)
  change α.1.v p' q' hpq = (Cochain.single _ m).v p' q' hpq
  rcases lt_trichotomy p' (-((0 : ℕ) : ℤ)) with hp | hp | hp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, p' = -(j : ℤ) := ⟨(-p').toNat, by omega⟩
    rw [hα j (by omega) q' hpq, Cochain.single_v_eq_zero _ _ _ _ _ (by omega)]
  · subst hp
    obtain rfl : q' = m := by omega
    rw [Cochain.single_v, Iso.hom_inv_id_assoc]
  · exact (chains_X_isZero R _ p' (by omega)).eq_of_src _ _
end GlobalTheory.EtC.RowVanish
