-- Prove2me | Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedAreaClassInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedAreaClassInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:21:43.847133+00:00
-- url     : https://prove2.me/theorems/0821869d-b81e-4794-85a3-193149e09ad9
-- title:
--   Normalized Area Class Invariant
-- statement:
--   Definitions and structural lemmas for Normalized Area Class Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalizedAreaClassInvariant.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UniformizationHolds
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConjEquidistrib
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped nonZeroDivisors Pointwise
open GlobalTheory.IndefiniteRowSideFullHecke.EquidistributedConjugates
end GlobalTheory.ConjEquidistrib


