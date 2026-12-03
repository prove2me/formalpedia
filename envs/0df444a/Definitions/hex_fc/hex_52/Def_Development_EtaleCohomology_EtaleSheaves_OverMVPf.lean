-- Prove2me | Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- name    : Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:36.956821+00:00
-- url     : https://prove2.me/theorems/fc5201ec-6a6f-5d48-a600-9346ab60d5db
-- title:
--   Over MVPf
-- statement:
--   Definitions and structural lemmas for Over MVPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_5b.hex_bb.Thm_LateralTheory_E_InjStepPf_resO_comp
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
namespace LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
@[reassoc]
theorem resO_fst (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) :
    resO p h ≫ pullback.fst p U.ι = pullback.fst p V.ι := by
  simp only [resO, pullback.map, pullback.lift_fst, Category.comp_id]
instance resO_open (p : X ⟶ S) {V U : S.Opens} (h : V ≤ U) : IsOpenImmersion (resO p h) := by
  have : IsOpenImmersion (resO p h ≫ pullback.fst p U.ι) := by rw [resO_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst p U.ι)
theorem range_sub {T : Scheme.{0}} (U : S.Opens) (a : T ⟶ U) :
    Set.range (a ≫ U.ι) ⊆ (U : Set S) := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι]
  exact ⟨_, rfl⟩
abbrev PP (p : X ⟶ S) (V W : S.Opens) : Scheme.{0} :=
  pullback (resO p (le_sup_left : V ≤ V ⊔ W)) (resO p (le_sup_right : W ≤ V ⊔ W))
abbrev g0 (p : X ⟶ S) (V W : S.Opens) : PP p V W ⟶ S := pullback.fst _ _ ≫ pullback.fst p V.ι ≫ p
theorem overOpenPullbackStructureMap_eq_via_left_open (p : X ⟶ S) (V W : S.Opens) : g0 p V W = pullback.fst _ _ ≫ pullback.snd p V.ι ≫ V.ι := by
  rw [g0, pullback.condition]
theorem overOpenPullbackStructureMap_eq_via_right_open (p : X ⟶ S) (V W : S.Opens) : g0 p V W = pullback.snd _ _ ≫ pullback.snd p W.ι ≫ W.ι := by
  rw [g0, ← pullback.condition, ← resO_fst_assoc p (le_sup_left : V ≤ V ⊔ W), pullback.condition_assoc, resO_fst_assoc]
theorem overOpenPullbackStructureMap_range_subset_inter (p : X ⟶ S) (V W : S.Opens) :
    Set.range (g0 p V W) ⊆ Set.range (V ⊓ W).ι := by
  rw [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_inf]
  intro s hs
  refine ⟨?_, ?_⟩
  · rw [overOpenPullbackStructureMap_eq_via_left_open, ← Category.assoc] at hs; exact range_sub V _ hs
  · rw [overOpenPullbackStructureMap_eq_via_right_open, ← Category.assoc] at hs; exact range_sub W _ hs
def kk (p : X ⟶ S) (V W : S.Opens) : PP p V W ⟶ overO p (V ⊓ W) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p V.ι) (IsOpenImmersion.lift (V ⊓ W).ι (g0 p V W) (overOpenPullbackStructureMap_range_subset_inter p V W))
    (by rw [IsOpenImmersion.lift_fac, Category.assoc])
def ee (p : X ⟶ S) (V W : S.Opens) : overO p (V ⊓ W) ⟶ PP p V W :=
  pullback.lift (resO p (inf_le_left : V ⊓ W ≤ V)) (resO p (inf_le_right : V ⊓ W ≤ W))
    (by rw [resO_comp, resO_comp])
end LateralTheory.E.OverMVPf


