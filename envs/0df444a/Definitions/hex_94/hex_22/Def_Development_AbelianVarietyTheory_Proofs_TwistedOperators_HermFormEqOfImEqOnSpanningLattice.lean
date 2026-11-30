-- Prove2me | Definitions.hex_94.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImEqOnSpanningLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImEqOnSpanningLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:25:58.347293+00:00
-- url     : https://prove2.me/theorems/9422e5f0-ef80-46a3-a06e-5b1cda4c63ff
-- title:
--   Herm Form Eq Of Im Eq On Spanning Lattice
-- statement:
--   Definitions and structural lemmas for Herm Form Eq Of Im Eq On Spanning Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImEqOnSpanningLattice.lean

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable def hermFormImPullback {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)
    (h : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) :
    (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y w => (hermForm Hm (h y) (h w)).im)
    (fun a b w => by simp [hermForm, add_dotProduct])
    (fun c a w => by
      rw [show h (c • a) = (c : ℂ) • h a by rw [← map_smul]; rfl]
      simp [hermForm, smul_dotProduct, Complex.smul_im])
    (fun y a b => by simp [hermForm, Matrix.mulVec_add, dotProduct_add])
    (fun c y a => by
      rw [show h (c • a) = (c : ℂ) • h a by rw [← map_smul]; rfl]
      simp [hermForm, star_smul, Matrix.mulVec_smul, dotProduct_smul])
end GlobalTheory


