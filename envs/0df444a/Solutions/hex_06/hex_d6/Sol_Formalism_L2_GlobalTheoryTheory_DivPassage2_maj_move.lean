-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:11.869211+00:00
-- url     : https://prove2.me/submissions/a12c4720-1d1e-492b-aa45-3aa3bc4cfc23

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (ρ : Γ →* Matrix (Fin n) (Fin n) K)
    (hI : ∀ (g : Γ) v (x y : Fin n → K), majAt (Pi.basisFun K (Fin n)) X v (ρ g *ᵥ x) (ρ g *ᵥ y) =
      majAt (Pi.basisFun K (Fin n)) X v x y) (g : Γ) (v : InfinitePlace K) (x y : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v (ρ g *ᵥ x) y = majAt (Pi.basisFun K (Fin n)) X v x (ρ g⁻¹ *ᵥ y) := by
  have e := hI g v x (ρ g⁻¹ *ᵥ y)
  rwa [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at e
end Formalism.L2.GlobalTheoryTheory.DivPassage2
