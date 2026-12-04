-- Prove2me | solution 1 for Formalism.L2.SG.DataCut.locResChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:03:03.79313+00:00
-- url     : https://prove2.me/submissions/ee966aaf-7e16-41ce-9022-e178c83c89b2

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_96.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensitySumsAndDomination
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Theorems.hex_56.hex_46.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_span_resChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
namespace Formalism.L2.SG.DataCut
theorem _root_.solution {F : Type} [Field F] [NumberField F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Loc.resChar p = Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.resChar p.asIdeal := by
  unfold Loc.resChar
  rw [ringChar.eq_iff]
  refine ⟨fun x => ?_⟩
  have h1 : ((x : ℕ) : 𝓞 F ⧸ p.asIdeal) = Ideal.Quotient.mk p.asIdeal (x : 𝓞 F) := (map_natCast _ x).symm
  rw [h1, Ideal.Quotient.eq_zero_iff_mem]
  have h2 : ((x : 𝓞 F) ∈ p.asIdeal) ↔ (((x : ℕ) : ℤ) ∈ p.asIdeal.under ℤ) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  rw [h2, ← Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.span_resChar, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
end Formalism.L2.SG.DataCut
