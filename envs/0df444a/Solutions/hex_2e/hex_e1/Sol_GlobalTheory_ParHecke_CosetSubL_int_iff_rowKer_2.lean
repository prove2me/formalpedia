-- Prove2me | solution 2 for GlobalTheory.ParHecke.CosetSubL.int_iff_rowKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:20:33.633831+00:00
-- url     : https://prove2.me/submissions/68b9d133-df4c-4565-b94a-75158f03d0c0

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
import Theorems.hex_b2.hex_9c.Thm_GlobalTheory_ParHecke_CosetSubL_torus_inv_mul_int_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.ParHecke.CosetSubL
theorem _root_.solution [Fintype m] [DecidableEq m] {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset n) (y₀ : Matrix n m 𝒪[k])
    (κ : GL n 𝒪[k]) :
    (∀ i j, (((incG κ * torusElt k n ϖ (indic s))⁻¹).1 * inc y₀) i j ∈ 𝒪[k]) ↔
      LinearMap.range (red y₀).mulVecLin ≤ rowKer s κ := by
  have e1 : (incG κ * torusElt k n ϖ (indic s))⁻¹ = (torusElt k n ϖ (indic s))⁻¹ * incG κ⁻¹ := by
    rw [_root_.mul_inv_rev]
    congr 1
  have e2 : (incG κ⁻¹).1 * inc y₀ = inc ((κ⁻¹).1 * y₀) := Matrix.map_mul.symm
  have e3 : red ((κ⁻¹).1 * y₀) = red (k := k) (κ⁻¹).1 * red y₀ := Matrix.map_mul
  rw [e1, Units.val_mul, Matrix.mul_assoc, e2, torus_inv_mul_int_iff hϖ, rowKer, LinearMap.range_le_ker_iff,
    ← mulVecLin_mul, e3, ← Matrix.mul_assoc, ← toLin'_apply', map_eq_zero_iff _ toLin'.injective]
end GlobalTheory.ParHecke.CosetSubL
