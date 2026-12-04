-- Prove2me | Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:47:27.576382+00:00
-- url     : https://prove2.me/theorems/ff4b62d0-e041-5bc9-85e2-eda53fd9b2fe
-- title:
--   Lat BAsm
-- statement:
--   Definitions and structural lemmas for Lat BAsm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LatBAsm.lean

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Places
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Places
section Self
variable {D : D7}
end Self
section Norms
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
end Norms
section Const
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : Point D.host.E (D.R.rS + 1))
def cfac (q : Formalism.L2.SG.RealObj.FreeE w) : ℝ :=
  if selfP w q then 1 else if upperM w q then ((gS D : ℕ) : ℝ) ^ D.R.f else (((gS D : ℕ) : ℝ) ^ D.R.f)⁻¹
end Const
section Main
def recov {ι Q K : Type} [Field K] (φ : ι → (K →+* ℂ)) (x : ι → Q → ℂ) (q : Q) : K :=
  if h : ∃ a : K, ∀ v, x v q = φ v a then h.choose else 0
end Main
end Formalism.L2.SG.LatBAsm


