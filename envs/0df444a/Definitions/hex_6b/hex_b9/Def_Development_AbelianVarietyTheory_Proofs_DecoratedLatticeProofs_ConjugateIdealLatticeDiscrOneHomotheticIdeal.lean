-- Prove2me | Definitions.hex_6b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIdealLatticeDiscrOneHomotheticIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIdealLatticeDiscrOneHomotheticIdeal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:38:22.451861+00:00
-- url     : https://prove2.me/theorems/6bb905c3-91cf-555a-a5bb-f571f0a817e1
-- title:
--   Conjugate Ideal Lattice Discr One Homothetic Ideal
-- statement:
--   Definitions and structural lemmas for Conjugate Ideal Lattice Discr One Homothetic Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateIdealLatticeDiscrOneHomotheticIdeal.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UniformizationHolds
import Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalizedAreaClassInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConjLatticeCore
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
end GlobalTheory.ConjLatticeCore


