-- Prove2me | Definitions.hex_02.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightLieDerivativeRealEntryPolynomialFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightLieDerivativeRealEntryPolynomialFunction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:56:44.726924+00:00
-- url     : https://prove2.me/theorems/0255b22b-f2e2-5837-b982-c1bd6c265e50
-- title:
--   Right Lie Derivative Real Entry Polynomial Function
-- statement:
--   Definitions and structural lemmas for Right Lie Derivative Real Entry Polynomial Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightLieDerivativeRealEntryPolynomialFunction.lean

import Mathlib
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
namespace GlobalTheory.PolyRightDeriv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
end GlobalTheory.PolyRightDeriv
end


