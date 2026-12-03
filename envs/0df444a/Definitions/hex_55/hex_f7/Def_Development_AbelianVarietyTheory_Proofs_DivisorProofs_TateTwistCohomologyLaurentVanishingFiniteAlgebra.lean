-- Prove2me | Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:58:33.724352+00:00
-- url     : https://prove2.me/theorems/55f7be11-511d-568f-9e47-a8ec1faa11f7
-- title:
--   Tate Twist Cohomology Laurent Vanishing Finite Algebra
-- statement:
--   Definitions and structural lemmas for Tate Twist Cohomology Laurent Vanishing Finite Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebra.lean

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
namespace GlobalTheory.EtC.LaurentFinite
instance laurent_subsingleton (T : Type) [CommRing T] [Subsingleton T] :
    Subsingleton (LaurentPolynomial T) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (LaurentPolynomial.C (R := T)), Subsingleton.elim (1 : T) 0, map_zero]
end GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
noncomputable def laurentProd (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂] :
    LaurentPolynomial (T₁ × T₂) →+* LaurentPolynomial T₁ × LaurentPolynomial T₂ :=
  RingHom.prod (AddMonoidAlgebra.mapRingHom ℤ (RingHom.fst T₁ T₂))
    (AddMonoidAlgebra.mapRingHom ℤ (RingHom.snd T₁ T₂))
end GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
end GlobalTheory.EtC.LaurentFinite


