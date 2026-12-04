-- Prove2me | Definitions.hex_de.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultVTwistedDual
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultVTwistedDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:41:28.964161+00:00
-- url     : https://prove2.me/theorems/def6e6b7-995b-5beb-a33d-2fa9a6a77fc4
-- title:
--   Mult VTwisted Dual
-- statement:
--   Definitions and structural lemmas for Mult VTwisted Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MultVTwistedDual.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
namespace GlobalTheory.DualJump
open GlobalTheory.DRFil GlobalTheory.DRDual
end GlobalTheory.DualJump


