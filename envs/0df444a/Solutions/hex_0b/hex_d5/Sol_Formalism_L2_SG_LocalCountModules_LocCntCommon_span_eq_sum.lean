-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.span_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:48.722148+00:00
-- url     : https://prove2.me/submissions/a390e483-7d9c-4d0f-b42c-9650ce0b7f56

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (g : ι → V) (hG : IsUnit (gramH H g).det) (u : V)
    (hu : u ∈ Submodule.span E (Set.range g)) :
    u = ∑ i, (Matrix.vecMul (fun j => H.h u (g j)) (gramH H g)⁻¹) i • g i := by
  have hs : (∑ i, (Matrix.vecMul (fun j => H.h u (g j)) (gramH H g)⁻¹) i • g i) ∈
      Submodule.span E (Set.range g) :=
    (Submodule.mem_span_range_iff_exists_fun E).2 ⟨_, rfl⟩
  have h' : pairSpan H g ⟨u, hu⟩ = pairSpan H g ⟨_, hs⟩ := by
    show pairing H g u = pairing H g (∑ i, (Matrix.vecMul (fun j => H.h u (g j)) (gramH H g)⁻¹) i • g i)
    rw [pairing_sum, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
    rfl
  exact congrArg Subtype.val ((pairSpan_bij H g hG).1 h')
end Formalism.L2.SG.LocalCountModules.LocCntCommon
