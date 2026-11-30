-- Prove2me | Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:56.100669+00:00
-- url     : https://prove2.me/theorems/c111149f-0059-4271-9b66-5302aa8f8a6f
-- title:
--   PFlag Int Mu Prod
-- statement:
--   Definitions and structural lemmas for PFlag Int Mu Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
namespace FlagIntMuProd
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
def muOne : MvPolynomial (Fin N) ℚ := ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i : ℕ) < j), X i
def rhoBlockOne : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) < j then j - 1 - (i : ℕ) else N - 1 - (i : ℕ)
end FlagIntMuProd
end GroundTheory.Heights₂.Heights.LowerBoundFree


