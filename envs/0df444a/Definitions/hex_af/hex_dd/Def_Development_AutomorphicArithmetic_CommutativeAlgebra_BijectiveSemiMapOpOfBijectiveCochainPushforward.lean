-- Prove2me | Definitions.hex_af.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSemiMapOpOfBijectiveCochainPushforward
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSemiMapOpOfBijectiveCochainPushforward
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:47.713256+00:00
-- url     : https://prove2.me/theorems/afdd0915-24ab-5eb6-a88b-83fff4a9d627
-- title:
--   Bijective Semi Map Op Of Bijective Cochain Pushforward
-- statement:
--   Definitions and structural lemmas for Bijective Semi Map Op Of Bijective Cochain Pushforward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSemiMapOpOfBijectiveCochainPushforward.lean

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
noncomputable def UpperTheory.bijective_semiMap_op_of_bijective_cochain_pushforward.toRcx {R : Type} [CommRing R] {L B : Cx R} (ρ : SemiMap L B) :
    SemiMap L ((rcx (Int.castRingHom R)).obj B) where
  app U s := ((idSemi (Int.castRingHom R) B).app U s).comp (ρ.app U s)
  nat g s a := ((idSemi (Int.castRingHom R) B).nat g s _).trans
    (congrArg ((idSemi (Int.castRingHom R) B).app _ s) (ρ.nat g s a))
  comm U s t a := ((idSemi (Int.castRingHom R) B).comm U s t _).trans
    (congrArg ((idSemi (Int.castRingHom R) B).app U t) (ρ.comm U s t a))


