-- Prove2me | Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorFockUnitScaledBasisMonomial
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorFockUnitScaledBasisMonomial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:03:52.417995+00:00
-- url     : https://prove2.me/theorems/9b545ab6-ac30-56a7-885a-81a416b6255e
-- title:
--   Pure Tensor Fock Unit Scaled Basis Monomial
-- statement:
--   Definitions and structural lemmas for Pure Tensor Fock Unit Scaled Basis Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PureTensorFockUnitScaledBasisMonomial.lean

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.FockScal
open GlobalTheory.FockSubst
end GlobalTheory.FockScal


