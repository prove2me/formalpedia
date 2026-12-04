-- Prove2me | Definitions.hex_0d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateUnitaryAdelicIsoMapHaarFundamentalDomai
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateUnitaryAdelicIsoMapHaarFundamentalDomai
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:15:57.537663+00:00
-- url     : https://prove2.me/theorems/0d6c40a0-35e1-5fc9-ad54-ad775b5caa8a
-- title:
--   Conjugate Unitary Adelic Iso Map Haar Fundamental Domai
-- statement:
--   Definitions and structural lemmas for Conjugate Unitary Adelic Iso Map Haar Fundamental Domai, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateUnitaryAdelicIsoMapHaarFundamentalDomai.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainConjugateUnitaryAdeli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
namespace GlobalTheory.HaarConjImage
end GlobalTheory.HaarConjImage
end


