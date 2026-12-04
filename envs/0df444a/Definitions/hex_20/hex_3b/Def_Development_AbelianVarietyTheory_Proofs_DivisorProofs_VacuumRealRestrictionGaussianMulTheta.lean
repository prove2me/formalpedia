-- Prove2me | Definitions.hex_20.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionGaussianMulTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionGaussianMulTheta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:18:17.456601+00:00
-- url     : https://prove2.me/theorems/203be1db-1602-5f49-9751-9a8c0122679c
-- title:
--   Vacuum Real Restriction Gaussian Mul Theta
-- statement:
--   Definitions and structural lemmas for Vacuum Real Restriction Gaussian Mul Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumRealRestrictionGaussianMulTheta.lean

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableFockVacuumGaussianDefinitePairStatement
import Definitions.hex_5b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumRealRestrictionSatisfiesStandardThetaLawStatement
import Definitions.hex_62.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairUnitVacuumRealPointNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacRealForm
namespace GlobalTheory.VacRealForm
end GlobalTheory.VacRealForm


