-- Prove2me | Definitions.hex_b1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqualGaussNormTeichmullerCancel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqualGaussNormTeichmullerCancel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:58:17.290757+00:00
-- url     : https://prove2.me/theorems/b15a0783-bfaf-50d6-af1c-f339bcd4a7a6
-- title:
--   Equal Gauss Norm Teichmuller Cancel
-- statement:
--   Definitions and structural lemmas for Equal Gauss Norm Teichmuller Cancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqualGaussNormTeichmullerCancel.lean

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_04.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupPowEqPowISupNonnegStatement
import Definitions.hex_45.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisLocallyMonomialStatement
import Definitions.hex_96.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltRootOfUnityApproxRatioStatement
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.GaussCancel
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.GaussCancel
namespace GlobalTheory.GaussCancel
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.GaussCancel


