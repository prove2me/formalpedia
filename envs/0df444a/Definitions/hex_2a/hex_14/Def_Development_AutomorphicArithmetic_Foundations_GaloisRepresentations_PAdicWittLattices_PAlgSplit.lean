-- Prove2me | Definitions.hex_2a.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PAlgSplit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PAlgSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:42:34.942534+00:00
-- url     : https://prove2.me/theorems/2a14f9b2-bfcb-5047-a15c-c5d4f7c0c0c7
-- title:
--   PAlg Split
-- statement:
--   Definitions and structural lemmas for PAlg Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PAlgSplit.lean

import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_a3.hex_88.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsEvaluation
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TensorHomExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen piece IsHEig)
universe u v
namespace UpperTheory.Gal.G3.AlgebraSplitting
noncomputable def sec {A A' C J : Type} [CommRing A] [CommRing A'] [CommRing C] [Algebra A A'] [Algebra A C]
    (τ : J → (A' →ₐ[A] C)) : C ⊗[A] A' →ₐ[C] (J → C) :=
  Pi.algHom C (fun _ => C) fun j =>
    Algebra.TensorProduct.lift (AlgHom.id C C) (τ j) fun _ _ => Commute.all _ _
end UpperTheory.Gal.G3.AlgebraSplitting


