-- Prove2me | Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:58.411471+00:00
-- url     : https://prove2.me/theorems/0a05309f-58c9-5074-8e74-900e845f6809
-- title:
--   MMModel S
-- statement:
--   Definitions and structural lemmas for MMModel S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMModelS.lean

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_2c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Theorems.hex_42.hex_28.Thm_Formalism_L2_KerInert_MModel_X_mul_shift
import Theorems.hex_07.hex_04.Thm_Formalism_L2_KerInert_MModel_param
import Theorems.hex_dc.hex_f3.Thm_Formalism_L2_KerInert_MModel_scaleVC_smul
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_KerInert_MModel_sig_at
import Theorems.hex_88.hex_ae.Thm_Formalism_L2_KerInert_ModelP_X_mul_shift
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.MModelS
open PowerSeries
open Formalism.L2.Th1.A (shortW logSer expSer wpReg)
open Formalism.L2.KerInert.MModel (scaleVC scaleVC_smul param sig_at X_mul_shift)
variable {p : ℕ} [Fact p.Prime]
section EPart
open Formalism.L2.Th1.B (fExp fExp_add constantCoeff_fExp)
end EPart
section Comparison₂
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
end Comparison₂
end Formalism.L2.KerInert.MModelS


