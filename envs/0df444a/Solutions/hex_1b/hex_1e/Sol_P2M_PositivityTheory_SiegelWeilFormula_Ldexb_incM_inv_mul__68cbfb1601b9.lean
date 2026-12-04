-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_inv_mul__68cbfb1601b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:12.665367+00:00
-- url     : https://prove2.me/submissions/d3a27ddb-646f-4a43-96ce-2c0fd80614c6

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
import Theorems.hex_1e.hex_a8.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul__3fb9eb568002
import Theorems.hex_0c.hex_f4.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_one__8bbaae40635c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}
omit [NumberField E]
namespace PositivityTheory.SiegelWeilFormula.Ldexb
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (b : GL ι E) : incM F (b⁻¹).1 * incM F b.1 = 1 := by
  rw [← incM_mul', Units.inv_mul, incM_one']
end PositivityTheory.SiegelWeilFormula.Ldexb
