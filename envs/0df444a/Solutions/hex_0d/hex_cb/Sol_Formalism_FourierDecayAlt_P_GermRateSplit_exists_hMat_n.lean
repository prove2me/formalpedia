-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.exists_hMat_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:29.3056+00:00
-- url     : https://prove2.me/submissions/bf252664-da88-4228-923e-bbb52fa49534

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_exists_hMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (a : C.LPt) (ha : ∀ b ∈ a, 1 ≤ b.1 ∧ b.2 ≠ 0) (n : ℕ) (hn : D.ptSize a = n) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), U.hMat σ d = D.ptMatN a n := by
  subst hn
  obtain ⟨σ, d, -, hM⟩ := PBJ.Asm.exists_hMat a ha
  exact ⟨σ, d, hM⟩
end Formalism.FourierDecayAlt.P.GermRateSplit
