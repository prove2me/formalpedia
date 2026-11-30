-- Prove2me | Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsOrthonormalisation
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsOrthonormalisation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:38:11.44339+00:00
-- url     : https://prove2.me/theorems/c5e96e5c-a94f-5637-8c7e-9b86c17abe63
-- title:
--   Exists Orthonormalisation
-- statement:
--   Definitions and structural lemmas for Exists Orthonormalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsOrthonormalisation.lean

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_bd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameChartMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.Ker.Ortho
open ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData GlobalTheory.SW.Slab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
noncomputable def tri (x : Frame X.Ψ r) : Frame X.Ψ r :=
  fun τ => ((mat (bOf X x) τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ)
end GlobalTheory.Ker.Ortho
namespace GlobalTheory.Ker
end GlobalTheory.Ker


