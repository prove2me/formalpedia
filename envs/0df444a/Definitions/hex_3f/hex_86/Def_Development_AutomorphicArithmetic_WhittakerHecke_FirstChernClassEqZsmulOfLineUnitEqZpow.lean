-- Prove2me | Definitions.hex_3f.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassEqZsmulOfLineUnitEqZpow
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassEqZsmulOfLineUnitEqZpow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T23:45:23.645321+00:00
-- url     : https://prove2.me/theorems/3f86904b-46d5-579e-831f-d3b89ca6412d
-- title:
--   First Chern Class Eq Zsmul Of Line Unit Eq Zpow
-- statement:
--   Definitions and structural lemmas for First Chern Class Eq Zsmul Of Line Unit Eq Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FirstChernClassEqZsmulOfLineUnitEqZpow.lean

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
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
noncomputable def trivNat : glCat 1 ⟶ glCat 1 where
  app A := (SingleObj.mapHom _ _ (1 : GL (Fin 1) A →* GL (Fin 1) A)).toCatHom
  naturality A B f := by
    have : (1 : GL (Fin 1) B →* GL (Fin 1) B).comp (Matrix.GeneralLinearGroup.map f.hom) =
        (Matrix.GeneralLinearGroup.map f.hom).comp (1 : GL (Fin 1) A →* GL (Fin 1) A) := by
      ext x : 1
      simp
    change (SingleObj.mapHom _ _ ((1 : GL (Fin 1) B →* GL (Fin 1) B).comp (Matrix.GeneralLinearGroup.map f.hom))).toCatHom =
      (SingleObj.mapHom _ _ ((Matrix.GeneralLinearGroup.map f.hom).comp (1 : GL (Fin 1) A →* GL (Fin 1) A))).toCatHom
    rw [this]


