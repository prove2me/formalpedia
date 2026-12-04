-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieFD.discriminant_sq_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:03:15.74242+00:00
-- url     : https://prove2.me/submissions/f0f3ef98-7a8d-4df0-a5fb-31287de5f6f4

import Mathlib
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Definitions.hex_50.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcArith
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_02.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FieldDictionaryHolds
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Theorems.hex_b0.hex_74.Thm_Formalism_L2_SG_Pf_AlTieFD_totally_complex_quadratic
import Theorems.hex_a1.hex_fa.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_discr_sq
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieFD
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.AlTieFD
theorem _root_.solution : VInvEqHalfRootDiscriminant (D := D) := by
  unfold VInvEqHalfRootDiscriminant Formalism.HermitianLatticesTheory.vInv
  have h6 : Formalism.HermitianLatticesTheory.fDeg D.host.E = Module.finrank ℚ D.host.F := totally_complex_quadratic
  rw [h6, Formalism.L2.SG.NGCut.LeadingMinorIntegrality.discr_sq]
  congr 1
  push_cast
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  have hf : (0 : ℝ) < Module.finrank ℚ D.host.F := by exact_mod_cast Module.finrank_pos
  field_simp
  norm_num
end Formalism.L2.SG.Pf.AlTieFD
