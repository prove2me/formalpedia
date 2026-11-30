-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:04:12.90293+00:00
-- url     : https://prove2.me/submissions/1e9dff69-590a-4b2a-9082-dcea28b072f8

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_60.hex_59.Thm_GlobalTheory_ParahoricConjBlocks_val_inv_torusElt
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ)
  (x : Matrix (A ⊕ D) (A ⊕ D) k)
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution (i j : A ⊕ D) :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)) i j =
      (ϖ : k) ^ (-(Sum.elim 0 e i : ℤ)) * x i j * (ϖ : k) ^ (Sum.elim 0 e j : ℤ) := by
  have h1 : ((mtor (A := A) ϖ e)⁻¹.val : Matrix (A ⊕ D) (A ⊕ D) k) =
      diagonal fun i => (ϖ : k) ^ (-(Sum.elim 0 e i : ℤ)) := val_inv_torusElt _ _
  have h2 : ((mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k) =
      diagonal fun i => (ϖ : k) ^ (Sum.elim 0 e i : ℤ) := val_torusElt _ _
  rw [h1, h2, mul_diagonal, diagonal_mul]
end GlobalTheory.ParahoricConjBlocks
