-- Prove2me | Definitions.hex_ce.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_QuasiIsoChainsOfCechConditionOfLocallySurjective
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_QuasiIsoChainsOfCechConditionOfLocallySurjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:44:34.026906+00:00
-- url     : https://prove2.me/theorems/ce1e7552-352b-5d94-9368-47147e83a86b
-- title:
--   Quasi Iso Chains Of Cech Condition Of Locally Surjective
-- statement:
--   Definitions and structural lemmas for Quasi Iso Chains Of Cech Condition Of Locally Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/QuasiIsoChainsOfCechConditionOfLocallySurjective.lean

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_ae.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjective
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
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
abbrev vtx {X : Spc} {Q : PSh} (p : X ⟶ disc.obj Q) : X.obj (op ⦋0⦌) ⟶ Q :=
  p.app (op ⦋0⦌)
lemma vtx_cond {X : Spc} {Q : PSh} (p : X ⟶ disc.obj Q) (n : SimplexCategoryᵒᵖ)
    (i : Fin (n.unop.len + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ n.unop i).op ≫ vtx p = p.app n := by
  have h := p.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op
  simpa using h
noncomputable def nerveMap {X : Spc} {Q : PSh} (p : X ⟶ disc.obj Q) :
    X ⟶ (Arrow.mk (vtx p)).cechNerve where
  app n := WidePullback.lift (p.app n) (fun i => X.map (SimplexCategory.const ⦋0⦌ n.unop i).op)
    (fun i => vtx_cond p n i)
  naturality n n' g := by
    apply WidePullback.hom_ext
    · intro i
      erw [Category.assoc, Category.assoc, WidePullback.lift_π]
      simp only [Arrow.cechNerve]
      erw [WidePullback.lift_π, WidePullback.lift_π]
      rw [← X.map_comp]
      congr 1
    · erw [Category.assoc, Category.assoc, WidePullback.lift_base]
      simp only [Arrow.cechNerve]
      erw [WidePullback.lift_base, WidePullback.lift_base]
      simpa using p.naturality g


