-- Prove2me | Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T15:00:20.438489+00:00
-- url     : https://prove2.me/theorems/2ba5538b-a39c-5163-9d24-262459e062da
-- title:
--   Etale Space Cohomology Eq Zero Of Simplicial Row Exact
-- statement:
--   Definitions and structural lemmas for Etale Space Cohomology Eq Zero Of Simplicial Row Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExact.lean

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Theorems.hex_21.hex_fb.Thm_GlobalTheory_EtC_ClsBasic_chains_d
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_97.hex_bd.Thm_P2M_GlobalTheory_EtC_ClsBasic_single_add__df83b13c2439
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
namespace GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
theorem const_d (P : PSh) : ((chains R).obj (disc.obj P)).d (-(((0 : ℕ) + 1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) = 0 := by
  rw [chains_d (R := R) (disc.obj P) 0, Fin.sum_univ_two]
  have h0 : (disc.obj P).δ (0 : Fin 2) = 𝟙 _ := rfl
  have h1 : (disc.obj P).δ (1 : Fin 2) = 𝟙 _ := rfl
  simp [h0, h1]
def dcoc (P : PSh) (m : ℤ) (t : (free R).obj P ⟶ (res R F).X m) (ht : t ≫ (res R F).d m (m + 1) = 0) :
    Cocycle ((chains R).obj (disc.obj P)) (res R F) m :=
  Cocycle.mk (Cochain.single (p := -((0 : ℕ) : ℤ)) (q := m) ((chainsXIso R (disc.obj P) 0).hom ≫ t) m) (m + 1) rfl (by
    rw [Cochain.δ_single _ m (m + 1) rfl (-(((0 : ℕ) + 1 : ℕ) : ℤ)) (m + 1) (by simp) rfl, const_d]
    simp [ht])
def dcl (P : PSh) (m : ℤ) (t : (free R).obj P ⟶ (res R F).X m) (ht : t ≫ (res R F).d m (m + 1) = 0) :
    H R (disc.obj P) F m :=
  CohomologyClass.mk (dcoc P m t ht)
theorem dcl_add (P : PSh) (m : ℤ) (t t' : (free R).obj P ⟶ (res R F).X m) (ht ht') (h) :
    dcl P m t ht + dcl P m t' ht' = dcl P m (t + t') h := by
  rw [dcl, dcl, dcl, ← CohomologyClass.mk_add]
  congr 1
  refine Cocycle.ext ?_
  change Cochain.single _ m + Cochain.single _ m = Cochain.single _ m
  rw [← single_add', Preadditive.comp_add]
def closedSub (P : PSh) (m : ℤ) : AddSubgroup ((free R).obj P ⟶ (res R F).X m) :=
  (Preadditive.rightComp ((free R).obj P) ((res R F).d m (m + 1))).ker
def dclHom (P : PSh) (m : ℤ) : closedSub (F := F) P m →+ H R (disc.obj P) F m :=
  AddMonoidHom.mk' (fun t => dcl P m t.1 t.2) (fun t t' => (dcl_add P m t.1 t'.1 t.2 t'.2 (t + t').2).symm)
end GlobalTheory.EtC.RowVanish
namespace GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
end GlobalTheory.EtC.RowVanish
namespace GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
end GlobalTheory.EtC.RowVanish


