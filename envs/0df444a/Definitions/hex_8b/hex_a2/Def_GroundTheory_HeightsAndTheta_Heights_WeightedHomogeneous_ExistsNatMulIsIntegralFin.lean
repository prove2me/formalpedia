-- Prove2me | Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:14:09.807042+00:00
-- url     : https://prove2.me/theorems/8ba24aab-5c75-5af5-9e3d-dbdd0d348683
-- title:
--   Exists Nat Mul Is Integral Fin
-- statement:
--   Definitions and structural lemmas for Exists Nat Mul Is Integral Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsNatMulIsIntegralFin.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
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
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
namespace OneBlockPoints
section Denominators
variable {K : Type} [Field K] [NumberField K]
end Denominators
section Forms
variable {K : Type} [Field K] [NumberField K] {e r : ℕ}
omit [NumberField K] in

def pairsToCone (z : (Σ _ : Unit, Fin (e + 1) × Fin (r + 1)) → ℂ) : Cone (oneBlockSizes e r) ℂ :=
  fun _ v ↦ z ⟨(), oneBlockIndex e r v⟩
end Forms
section OfLattice
variable {K : Type} [Field K] [NumberField K]
def embEquiv {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) : Fin d ≃ (K →+* ℂ) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, NumberField.Embeddings.card K ℂ, ← RingOfIntegers.rank,
      Module.finrank_eq_card_basis om, Fintype.card_fin])
end OfLattice
section OfStandard
variable {K : Type} [Field K] [NumberField K]
end OfStandard
end OneBlockPoints
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


