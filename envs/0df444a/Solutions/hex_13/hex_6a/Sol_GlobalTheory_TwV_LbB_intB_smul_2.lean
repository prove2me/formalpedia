-- Prove2me | solution 2 for GlobalTheory.TwV.LbB.intB_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:39.31717+00:00
-- url     : https://prove2.me/submissions/e11639e6-6d86-4989-9220-7c7ee424083d

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_6c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulVecMemColSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.UG Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.LbB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {p n : ℕ} {G : GAtP p}
namespace GlobalTheory.TwV.LbB
theorem _root_.solution (A : LocAt F E n G) (hW : LocInt A) (v : Fin G.P.nV) (c : G.P.W v) (t : Fin n → G.P.Qq v) (h : IntB A v t) :
    IntB A v (c • t) := by
  intro a
  have : (fun k => A.eQ v ((c • t) k)) = A.eQ v (algebraMap (G.P.W v) (G.P.Qq v) c) • (fun k => A.eQ v (t k)) := by
    funext k
    rw [Pi.smul_apply, Algebra.smul_def, map_mul]
    rfl
  rw [this, Matrix.mulVec_smul]
  exact mul_mem ((hW v _).1 ⟨c, rfl⟩) (h a)
end GlobalTheory.TwV.LbB
