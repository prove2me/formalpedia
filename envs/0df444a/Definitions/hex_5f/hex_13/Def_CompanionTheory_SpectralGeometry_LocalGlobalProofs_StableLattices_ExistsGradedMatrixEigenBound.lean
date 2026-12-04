-- Prove2me | Definitions.hex_5f.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBound
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:33:33.537247+00:00
-- url     : https://prove2.me/theorems/5f13f619-846f-5475-a2f3-2218c28d1cb9
-- title:
--   Exists Graded Matrix Eigen Bound
-- statement:
--   Definitions and structural lemmas for Exists Graded Matrix Eigen Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
noncomputable section
namespace GlobalTheory.CompanionTheory.UGeo.SpecGrad
variable {n : ℕ}
def cj (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  U * diagonal (fun i => (d i : ℂ)) * Uᴴ
variable {U : Matrix (Fin n) (Fin n) ℂ}
end GlobalTheory.CompanionTheory.UGeo.SpecGrad


