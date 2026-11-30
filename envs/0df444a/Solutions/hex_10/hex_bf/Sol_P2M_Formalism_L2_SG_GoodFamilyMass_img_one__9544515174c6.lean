-- Prove2me | solution 1 for P2M_Formalism_L2_SG_GoodFamilyMass_img_one__9544515174c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:05.501131+00:00
-- url     : https://prove2.me/submissions/fda8fae4-4eb3-4d07-9b39-c59eb8e80f38

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
namespace Formalism.L2.SG.GoodFamilyMass
theorem _root_.solution (Λ : Submodule M.L.O V) : img (1 : V ≃ₗ[E] V) Λ = Λ := by
  unfold img
  have h1 : ((1 : V ≃ₗ[E] V) : V →ₗ[E] V).restrictScalars M.L.O = LinearMap.id := LinearMap.ext fun x => rfl
  rw [h1, Submodule.map_id]
end Formalism.L2.SG.GoodFamilyMass
