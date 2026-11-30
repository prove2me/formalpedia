-- Prove2me | Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:04.256923+00:00
-- url     : https://prove2.me/theorems/fc8510da-c315-5fe4-a0f9-3f04063676ea
-- title:
--   Right Coset Action Measure Preserving
-- statement:
--   Definitions and structural lemmas for Right Coset Action Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightCosetActionMeasurePreserving.lean

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section embG
variable {k p ρ : ℕ}
end embG
section muN
variable {k : ℕ}
def psiL (k p ρ : ℕ) (x : U.RC k p ρ × ((G.UT p → ℂ) × Mt k ρ)) : Mt k (p + ρ) :=
  Matrix.of.symm (U.embG k p ρ (Matrix.of x.2.2) * U.muP k p ρ (G.upper x.2.1) * U.Rn k p ρ x.1)
end muN
section rc
variable {k p ρ : ℕ}
def actLin (y : B.Mat k ρ) : (Fin (2 * ρ + k + 1) → Fin p → ℂ) →ₗ[ℂ] (Fin (2 * ρ + k + 1) → Fin p → ℂ) where
  toFun c := fun v a => (y * Matrix.of c) v a
  map_add' c c' := by funext v a; rw [← Matrix.of_add_of, Matrix.mul_add]; rfl
  map_smul' t c := by funext v a; rw [← Matrix.smul_of, Matrix.mul_smul]; rfl
def swapL : (Fin (2 * ρ + k + 1) → Fin p → ℂ) ≃ₗ[ℂ] (Fin p → Fin (2 * ρ + k + 1) → ℂ) where
  toFun c := fun a v => c v a
  invFun c := fun v a => c a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
end rc
section right
end right
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas


