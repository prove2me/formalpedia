-- Prove2me | Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:26.766157+00:00
-- url     : https://prove2.me/theorems/4ec61b24-59ed-4ffb-a577-668a5b3550c9
-- title:
--   Twist Theorem All Powers Of Selmer Sup Lattice
-- statement:
--   Definitions and structural lemmas for Twist Theorem All Powers Of Selmer Sup Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistTheoremAllPowersOfSelmerSupLattice.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleIndexBoundAllPowersOfConditions
import Definitions.hex_31.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExportAllOfSixInputs
import Definitions.hex_1b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfCommStatement
import Definitions.hex_9d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmIntOfSupLawsStatement
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
namespace GlobalTheory.TwExportSup
end GlobalTheory.TwExportSup


