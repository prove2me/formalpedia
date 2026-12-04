-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.inSupp_iff_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:51.690243+00:00
-- url     : https://prove2.me/submissions/1fde8774-15ba-4d91-bd52-c01540c6d8d5

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_4b.hex_26.Thm_GlobalTheory_ParHeckeSource_mul_fromBlocks_diag
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_DatumEigen_inSupp_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {x : Matrix (A ⊕ D') (A ⊕ D) k} (hx : InSupp x) {j : GL (A ⊕ D) k}
    (hj : j ∈ parahoric k A D) (T : GL D k) :
    InSupp (x * (j * dg A T).val) ↔ IsIntM (x * (j * dg A T).val) := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  obtain ⟨-, h2, h3⟩ := (GlobalTheory.DatumEigen.inSupp_mul hx hj).1
  have e : x * (j * dg A T).val = fromBlocks (x * j.val).toBlocks₁₁ ((x * j.val).toBlocks₁₂ * T.val)
      (x * j.val).toBlocks₂₁ ((x * j.val).toBlocks₂₂ * T.val) := by
    rw [Units.val_mul, ← Matrix.mul_assoc, val_dg, mul_fromBlocks_diag]
  refine ⟨h, ?_, fun i l => ?_⟩
  · rw [e, toBlocks_fromBlocks₁₁]; exact h2
  · rw [e, fromBlocks_apply₂₁]; exact h3 i l
end GlobalTheory.ParHeckeSource
