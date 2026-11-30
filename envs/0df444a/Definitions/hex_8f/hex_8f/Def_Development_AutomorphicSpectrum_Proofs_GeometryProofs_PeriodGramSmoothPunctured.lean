-- Prove2me | Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:18.190068+00:00
-- url     : https://prove2.me/theorems/8f8fb96c-ac73-5b7f-b1de-ff55ffaa7a29
-- title:
--   Period Gram Smooth Punctured
-- statement:
--   Definitions and structural lemmas for Period Gram Smooth Punctured, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
def reCoords (z : Fin g → ℂ) : Fin g ⊕ Fin g → ℝ :=
  Sum.elim (fun k => (z k).re) (fun k => (z k).im)
def ofCoords (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ :=
  fun k => (v (.inl k) : ℂ) + Complex.I * (v (.inr k) : ℂ)
def realPeriods (p : Fin g ⊕ Fin g → Fin g → ℂ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  Matrix.of fun s i => reCoords (p i) s
def coordForm (p : Fin g ⊕ Fin g → Fin g → ℂ) (Em : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  ((realPeriods p)⁻¹)ᵀ * Em * (realPeriods p)⁻¹
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth


