-- Prove2me | Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:59:26.765595+00:00
-- url     : https://prove2.me/theorems/217f0e31-fa28-425b-8d35-347852fa8660
-- title:
--   Exists One Block Lin Monomial
-- statement:
--   Definitions and structural lemmas for Exists One Block Lin Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsOneBlockLinMonomial.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
section Values
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)
def oneBlockLin : MvPolynomial (Σ _ : Unit, Fin d × Fin (i + 1)) ℤ →+* MvPolynomial (Fin (i + 1)) (𝓞 K) :=
  eval₂Hom (Int.castRingHom _) fun p ↦ C (om p.2.1) * X p.2.2
def affEval : MvPolynomial (Fin (i + 1)) (𝓞 K) →+* FractionRing (MvPolynomial (Fin i) K) :=
  eval₂Hom ((algebraMap K (FractionRing (MvPolynomial (Fin i) K))).comp (algebraMap (𝓞 K) K)) (affGen K i)
def linForm (c : 𝓞 K) (j : Fin (i + 1)) : MvPolynomial (Σ _ : Unit, Fin d × Fin (i + 1)) ℤ :=
  ∑ a, C (om.repr c a) * X ⟨(), (a, j)⟩
def powForm (β : Fin (i + 1) →₀ ℕ) : MvPolynomial (Σ _ : Unit, Fin d × Fin (i + 1)) ℤ :=
  β.prod fun j n ↦ linForm om i 1 j ^ n
end Values
def oneBlockReindexEquiv (e r : ℕ) :
    Coord (oneBlockSizes e r) ≃ (Σ _ : Unit, Fin (e + 1) × Fin (r + 1)) where
  toFun := oneBlockReindex e r
  invFun := oneBlockReindexInv e r
  left_inv v := by rcases v with ⟨⟨⟩, q⟩; simp [oneBlockReindex, oneBlockReindexInv]
  right_inv p := by rcases p with ⟨⟨⟩, q⟩; simp [oneBlockReindex, oneBlockReindexInv]
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


