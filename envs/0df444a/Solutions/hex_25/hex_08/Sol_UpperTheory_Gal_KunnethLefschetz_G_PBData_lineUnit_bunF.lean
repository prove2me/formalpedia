-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.PBData.lineUnit_bunF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:28.181963+00:00
-- url     : https://prove2.me/submissions/c4138547-6a37-497d-b272-d4b97b8966dc

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Theorems.hex_c0.hex_40.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_bunF_snd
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
open UpperTheory.Gal.KunnethLefschetz.G.PBData
variable {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d)
namespace UpperTheory.Gal.KunnethLefschetz.G.PBData
theorem _root_.solution {V : Scheme.{0}} (x : V ⟶ T) (a : Fin 2 → (V ⟶ P.T')) (h : ∀ s, a s ≫ P.e = x) :
    lineUnit (P.bunF ≫ pullback.snd P.bunV (PGL.pr d) ≫ PGL.line d) (cechPt P.e 1 x a h) =
      P.w (a 0) (a 1) ((h 0).trans (h 1).symm) := by
  have hb : P.bunF ≫ pullback.snd P.bunV (PGL.pr d) ≫ PGL.line d = P.bunP ≫ PGL.line d := by
    rw [← Category.assoc, P.bunF_snd]
  rw [hb]
  change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1)
    (P.w (pts P.e (cechPt P.e 1 x a h) 0) (pts P.e (cechPt P.e 1 x a h) 1) (pts_eq P.e _ 0 1))) = _
  rw [P.w_congr (congrFun (pts_cechPt P.e x a h) 0) (congrFun (pts_cechPt P.e x a h) 1) _
    ((h 0).trans (h 1).symm)]
  ext
  simp [Matrix.det_fin_one]
end UpperTheory.Gal.KunnethLefschetz.G.PBData
