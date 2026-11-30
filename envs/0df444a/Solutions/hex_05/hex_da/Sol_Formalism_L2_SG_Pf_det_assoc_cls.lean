-- Prove2me | solution 1 for Formalism.L2.SG.Pf.det_assoc_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:43.529966+00:00
-- url     : https://prove2.me/submissions/b9c4e68a-e1fe-453f-8db1-f07af53cf9b6

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Theorems.hex_d1.hex_48.Thm_Formalism_L2_SG_Pf_bb_ne
import Theorems.hex_7b.hex_05.Thm_Formalism_L2_SG_Pf_det_assoc_of_cok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Mo : Loc.Model F E) {m : ℕ} (a b : Loc.Pt E (m + 1)) (c : Mo.Cls m) (hc1 : Mo.BB a c ≠ 0)
    (hc2 : Mo.BB b c ≠ 0) : IsUnit a.mat.det ∧ ∃ u : (Mo.R)ˣ, b.mat.det = a.mat.det * ((u : Mo.R) : E) := by
  obtain ⟨Z1, hZ1, i1⟩ := bb_ne Mo a c hc1
  obtain ⟨Z2, hZ2, i2⟩ := bb_ne Mo b c hc2
  have hreg : ∀ x, Z1.Z.det * x = 0 → x = 0 := by
    intro x hx
    have e := congrArg Mo.R.subtype hx
    rw [map_mul, RingHom.map_det, map_zero] at e
    have e2 := (Z1.unit.mul_right_eq_zero).1 e
    exact Subtype.val_injective (e2.trans (map_zero Mo.R.subtype).symm)
  obtain ⟨u, hu⟩ := det_assoc_of_cok Z1.Z Z2.Z ((Classical.choice i1).1.trans (Classical.choice i2).1.symm) hreg
  refine ⟨hZ1 ▸ Z1.unit, u, ?_⟩
  have e := congrArg Mo.R.subtype hu
  rw [map_mul, RingHom.map_det, RingHom.map_det] at e
  rw [← hZ1, ← hZ2]
  exact e
end Formalism.L2.SG.Pf
