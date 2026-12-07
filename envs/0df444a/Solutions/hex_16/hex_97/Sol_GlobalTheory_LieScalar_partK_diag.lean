-- Prove2me | solution 1 for GlobalTheory.LieScalar.partK_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:41.5197+00:00
-- url     : https://prove2.me/submissions/6386afae-6828-4010-b32c-d41d7acf7eec

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_c9.hex_38.Thm_GlobalTheory_LieScalar_partK_entry
import Theorems.hex_ed.hex_d8.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_mul_self
import Theorems.hex_ff.hex_19.Thm_GlobalTheory_InertParity_sgn_mul_self
import Theorems.hex_c0.hex_6e.Thm_GlobalTheory_LieFock_sgn_mul_self
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_MixedSignature_sgn_mul_self
import Theorems.hex_c0.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_sgn_mul_self
import Theorems.hex_f8.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_sgn_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
variable {n : ℕ} {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}
namespace GlobalTheory.LieScalar
theorem _root_.solution (hF : IsUnit F.det) (j : Fin n) : (F * partK F ε X * F⁻¹) j j = (F * X * F⁻¹) j j := by
  rw [partK_entry hF, sgn_mul_self]
  ring
end GlobalTheory.LieScalar
