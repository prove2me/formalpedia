-- Prove2me | Definitions.hex_85.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_FiniteOverHenselianFibreIdempotentsLift
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_FiniteOverHenselianFibreIdempotentsLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:22.177019+00:00
-- url     : https://prove2.me/theorems/85ae5ede-06d7-566a-89b2-0e37bec33d0c
-- title:
--   Finite Over Henselian Fibre Idempotents Lift
-- statement:
--   Definitions and structural lemmas for Finite Over Henselian Fibre Idempotents Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/FiniteOverHenselianFibreIdempotentsLift.lean

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
namespace UpperTheory.Cb.RestrictionHomomorphisms
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
abbrev mI (A : Type) [CommRing A] [IsLocalRing A] (S : Type) [CommRing S] [Algebra A S] : Ideal S :=
  (IsLocalRing.maximalIdeal A).map (algebraMap A S)
def resHom (A : Type) [CommRing A] [IsLocalRing A] (S : Type) [CommRing S] [Algebra A S] :
    IsLocalRing.ResidueField A →+* S ⧸ mI A S :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal A) ((Ideal.Quotient.mk (mI A S)).comp (algebraMap A S))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))
end UpperTheory.Cb.RestrictionHomomorphisms


