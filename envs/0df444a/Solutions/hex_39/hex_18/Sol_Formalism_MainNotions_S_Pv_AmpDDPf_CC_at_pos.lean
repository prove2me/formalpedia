-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.at_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:51.242671+00:00
-- url     : https://prove2.me/submissions/a289724e-30a5-4446-9c40-8b11000cfe7b

import Definitions.hex_31.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_ClosedExistsOfCompact
import Definitions.hex_7e.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_EtEquiv
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.C2
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}
    (hR0 : μR ≠ 0) (hRc : μR {x | Matrix.of x ∉ RStab k r γ} = 0) : ∃ T : ℕ, μR (AT (k := k) (r := r) γ T) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hU : μR {x : Mt k r | Matrix.of x ∈ RStab k r γ} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null hcon)
    obtain ⟨T, hT⟩ := exists_nat_ge (Formalism.FourierDecayAlt.B.gN (Matrix.of y))
    exact Set.mem_iUnion.2 ⟨T, hy, hT⟩
  have : μR Set.univ = 0 := by
    refine measure_mono_null (fun y _ => ?_) (measure_union_null hU hRc)
    by_cases h : Matrix.of y ∈ RStab k r γ
    · exact Or.inl h
    · exact Or.inr h
  exact hR0 (Measure.measure_univ_eq_zero.mp this)
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
