-- Prove2me | solution 1 for GlobalTheory.lieLat_relIndex_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:20.659678+00:00
-- url     : https://prove2.me/submissions/720d3236-3531-47ec-a902-bcebd06c0c52

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_34.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointPropertiesStatement
import Definitions.hex_4c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLatticeStatement
import Definitions.hex_39.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegralStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDualStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEndLatticeTraceOneStatement
import Definitions.hex_61.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfTraceIntegralUnramifiedStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralTraceOneUnramifiedStatement
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndexStatement
import Definitions.hex_70.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDualIndex
import Theorems.hex_a9.hex_c2.Thm_GlobalTheory_LieDisc_relIndex_lieLat_dualLie
import Theorems.hex_77.hex_46.Thm_GlobalTheory_LieDisc_closure_dualLie
import Theorems.hex_8c.hex_19.Thm_GlobalTheory_T_imaginary_lattice_scaling_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ →
    (lieLat G Λ).relIndex (AddSubgroup.closure {Y : Matrix (Fin r) (Fin r) E | Y.trace = 0 ∧
      (∀ u w, herm G (Y *ᵥ u) w + herm G u (Y *ᵥ w) = 0) ∧
      ∀ X ∈ lieLat G Λ, IsIntegral ℤ (Matrix.trace (X * Y))}) = r ^ fdeg E := by
  intro E _ _ _ r G Λ hr hU hS
  have hr0 : r ≠ 0 := by omega
  rw [LieDisc.closure_dualLie, LieDisc.relIndex_lieLat_dualLie hr0 hU hS]
  exact GlobalTheory.T.imaginary_lattice_scaling_index E r hU (by omega)
end GlobalTheory
