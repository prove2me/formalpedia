-- Prove2me | Definitions.hex_18.hex_82.Def_Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsLatticeIndexOfInjectiveEndomorphism
-- name    : Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsLatticeIndexOfInjectiveEndomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:39:21.645293+00:00
-- url     : https://prove2.me/theorems/188232de-e19e-5857-91bd-5d0d28d6d39e
-- title:
--   Exists Lattice Index Of Injective Endomorphism
-- statement:
--   Definitions and structural lemmas for Exists Lattice Index Of Injective Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsLatticeIndexOfInjectiveEndomorphism.lean

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
import Definitions.hex_92.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W
namespace UpperTheory.LocIdx
open GroundTheory.Heights₂.Heights.LatticeLemmas
section
variable {E V : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} [AddCommGroup V]
  [Module (P.adicCompletion E) V] [Module (P.adicCompletionIntegers E) V]
  [IsScalarTower (P.adicCompletionIntegers E) (P.adicCompletion E) V]
end
end UpperTheory.LocIdx


