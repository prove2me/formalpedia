-- Prove2me | Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:21:15.549168+00:00
-- url     : https://prove2.me/theorems/c7db811d-ec6e-593e-b6bb-cf38bfde4c64
-- title:
--   Map Mul Vec Of Mem TD
-- statement:
--   Definitions and structural lemmas for Map Mul Vec Of Mem TD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulVecOfMemTD.lean

import Mathlib
import Definitions.hex_8c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoRows
import Definitions.hex_27.hex_98.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarMapLinearScalingByDeterminant
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace GlobalTheory.HaarLin
def TD (R : Type) [CommRing R] (κ : Type) [Fintype κ] [DecidableEq κ] : Submonoid (Matrix κ κ R) :=
  Submonoid.closure ({M | ∃ i j : κ, ∃ c : R, i ≠ j ∧ M = Matrix.transvection i j c} ∪
    {M | ∃ d : κ → Rˣ, M = Matrix.diagonal fun i => (d i : R)})
def HasStableRangeOne (R : Type) [CommRing R] : Prop := ∀ a b : R, IsCoprime a b → ∃ t : R, IsUnit (a + t * b)
end GlobalTheory.HaarLin
open NumberField MeasureTheory Matrix
open scoped NNReal ENNReal
namespace GlobalTheory.HaarLin
end GlobalTheory.HaarLin


