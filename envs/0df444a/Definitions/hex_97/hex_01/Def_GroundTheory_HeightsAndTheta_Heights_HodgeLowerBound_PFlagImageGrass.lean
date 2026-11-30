-- Prove2me | Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:04:00.819806+00:00
-- url     : https://prove2.me/theorems/970174e4-d9b5-417c-a806-fa9445d34729
-- title:
--   PFlag Image Grass
-- statement:
--   Definitions and structural lemmas for PFlag Image Grass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
namespace FlagImageGrass
section Cone
variable {K : Type} {ι : K → Type}
end Cone
section Rows
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)
def genTop (τ : Ψ) : Matrix (Fin j) (Fin (j + (N - j))) (MvPolynomial (Ψ × Fin N × Fin N) ℚ) :=
  Matrix.of fun a b => X (τ, Fin.castLE (by omega) a, Fin.cast hN b)
def genZ (t : Fin (Fintype.card Ψ)) :
    Matrix (Fin j) (Fin (N - j)) (MvPolynomial (Fin (Fintype.card Ψ) × Fin j × Fin (N - j)) ℚ) :=
  Matrix.of fun a b => X (t, a, b)
def toOnePipe : MvPolynomial (Ψ × Fin N × Fin N) ℚ →ₐ[ℚ]
    MvPolynomial (Fin (Fintype.card Ψ) × Fin j × Fin (N - j)) ℚ :=
  aeval fun x => if h : (x.2.1 : ℕ) < j then
    onePipe (genZ Ψ N j (Fintype.equivFin Ψ x.1)) ⟨x.2.1, h⟩ (Fin.cast hN.symm x.2.2) else 0
def genTopF (τ : Ψ) : Matrix (Fin j) (Fin (j + (N - j))) (ΩFl Ψ N) :=
  (genTop Ψ N j hN τ).map (algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N))
def genLead (τ : Ψ) : Matrix (Fin j) (Fin j) (ΩFl Ψ N) :=
  (genTopF Ψ N j hN τ).submatrix id (Fin.castAdd (N - j))
def toFlag : MvPolynomial (Fin (Fintype.card Ψ) × Fin j × Fin (N - j)) ℚ →ₐ[ℚ] ΩFl Ψ N :=
  aeval fun x => ((genLead Ψ N j hN ((Fintype.equivFin Ψ).symm x.1))⁻¹ *
    genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm x.1)) x.2.1 (Fin.natAdd j x.2.2)
end Rows
end FlagImageGrass
end GroundTheory.Heights₂.Heights.LowerBoundFree


