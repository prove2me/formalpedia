-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.uRep_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:08.607426+00:00
-- url     : https://prove2.me/submissions/b595f15b-dfb3-4ac0-8149-11076a9c1f03

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_BridgeCSchur_continuous_umat
import Theorems.hex_3f.hex_e0.Thm_Formalism_MainNotions_BridgeCSchur_umat_mem
import Theorems.hex_04.hex_09.Thm_Formalism_MainNotions_BridgeLemma_continuous_umat
import Theorems.hex_8f.hex_bd.Thm_PositivityTheory_UnitaryDecomposition_u_adj
import Theorems.hex_3f.hex_26.Thm_PositivityTheory_UnitaryDecomposition_u_mul
import Theorems.hex_56.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_continuous_umat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace PositivityTheory.UnitaryDecomposition
theorem _root_.solution (hU : IsURepOn (UJset ε') σ) : URep fun h : UJ ε' => σ (um h) :=
  ⟨u_mul hU, u_adj hU, fun g => hU.2.1 _ (umat_mem g), fun x => (hU.2.2 x).comp_continuous continuous_umat umat_mem⟩
end PositivityTheory.UnitaryDecomposition
