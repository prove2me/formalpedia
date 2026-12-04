-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.DeltaC.trace_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:10.233331+00:00
-- url     : https://prove2.me/submissions/e8603bf5-aa6f-4bc4-adcc-6f15d4bbf09f

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_58.hex_20.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaB_trace_isIntegral_rank2
import Theorems.hex_2b.hex_29.Thm_Formalism_L2_SG_Pf_LocModel_LM_DeltaC_mem_of_isIntegral_fp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM Formalism.L2.SG.Pf.LocModel.LM.DeltaC
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.L2.SG.Pf.LocModel.LM.DeltaC
theorem _root_.solution (L : LocAt F E sig p) {y : L.Ep} (hy : y ∈ L.O) : Algebra.trace L.Fp L.Ep y ∈ 𝒪[L.Fp] := by
  haveI := L.free
  haveI : Module.Finite L.Fp L.Ep := by
    first
    | exact Module.finite_of_finrank_eq_succ L.rank
    | exact Module.finite_of_finrank_pos (by rw [L.rank]; norm_num)
    | exact FiniteDimensional.of_finrank_pos (by rw [L.rank]; norm_num)
  have b := Module.finBasisOfFinrankEq L.Fp L.Ep L.rank
  rw [L.O_def] at hy
  exact mem_of_isIntegral_fp L (DeltaB.trace_isIntegral_rank2 b hy)
end Formalism.L2.SG.Pf.LocModel.LM.DeltaC
