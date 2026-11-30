-- Prove2me | solution 1 for P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___b1cb4ac601e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:16:20.408108+00:00
-- url     : https://prove2.me/submissions/37d263e7-4cc3-4d8c-a707-0975598d6447

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_60.hex_59.Thm_GlobalTheory_ParahoricConjBlocks_val_inv_torusElt
import Theorems.hex_37.hex_56.Thm_GlobalTheory_ParahoricConjBlocks_conj_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ)
  (x : Matrix (A ⊕ D) (A ⊕ D) k)
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₂₂ =
      ((torusElt k D ϖ e)⁻¹.val * x.toBlocks₂₂ * (torusElt k D ϖ e).val : Matrix D D k) := by
  have h1 : ((torusElt k D ϖ e)⁻¹.val : Matrix D D k) = diagonal fun i => (ϖ : k) ^ (-e i) := val_inv_torusElt _ _
  have h2 : ((torusElt k D ϖ e).val : Matrix D D k) = diagonal fun i => (ϖ : k) ^ e i := val_torusElt _ _
  rw [h1, h2]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [toBlocks₂₂, of_apply]
  rw [conj_apply]
  simp
end GlobalTheory.ParahoricConjBlocks
