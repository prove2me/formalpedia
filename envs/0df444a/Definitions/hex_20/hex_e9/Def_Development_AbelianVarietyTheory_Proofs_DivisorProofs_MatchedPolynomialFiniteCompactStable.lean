-- Prove2me | Definitions.hex_20.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T03:00:06.525475+00:00
-- url     : https://prove2.me/theorems/20e9ba9b-8e13-5400-8321-7c71b99dc88f
-- title:
--   Matched Polynomial Finite Compact Stable
-- statement:
--   Definitions and structural lemmas for Matched Polynomial Finite Compact Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolynomialFiniteCompactStable.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_0e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSchwartzPairingSymmetric
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.DescB.FinKMatch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
end GlobalTheory.ThK.DescB.FinKMatch
end


