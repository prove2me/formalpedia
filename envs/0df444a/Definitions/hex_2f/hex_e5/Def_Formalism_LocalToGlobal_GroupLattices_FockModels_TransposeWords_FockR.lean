-- Prove2me | Definitions.hex_2f.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockR
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockR
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T07:03:37.02588+00:00
-- url     : https://prove2.me/theorems/2fe5f727-4859-4459-a15f-e427daa9346a
-- title:
--   Fock R
-- statement:
--   Definitions and structural lemmas for Fock R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/FockR.lean

import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
def fockR {σ R : Type*} [CommRing R] (f g : MvPolynomial σ R) : R :=
  ∑ m ∈ f.support, f.coeff m * g.coeff m * ((∏ k ∈ m.support, (m k).factorial : ℕ) : R)
def toK (O K : Type*) [CommRing O] [CommRing K] [Algebra O K] {σ : Type*} : MvPolynomial σ O →ₗ[O] MvPolynomial σ K :=
  (mapAlgHom (Algebra.ofId O K)).toLinearMap
end Formalism.L2.G.Model.TS


