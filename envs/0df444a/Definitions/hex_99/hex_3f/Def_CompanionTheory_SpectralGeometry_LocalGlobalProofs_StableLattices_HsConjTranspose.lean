-- Prove2me | Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:17:13.001766+00:00
-- url     : https://prove2.me/theorems/993fdf57-37bd-55fb-83d5-259f1828a082
-- title:
--   Hs Conj Transpose
-- statement:
--   Definitions and structural lemmas for Hs Conj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HsConjTranspose.lean

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
namespace GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
def Pz (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 - A * A
def nsq (y : Fin n → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2
def tauG (A g : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -(1 / 2) * Real.log (Formalism.REAL.hs (g * Pm A) * (1 + Formalism.REAL.hs (g * Pz A)))
end GlobalTheory.CompanionTheory.UGeo


