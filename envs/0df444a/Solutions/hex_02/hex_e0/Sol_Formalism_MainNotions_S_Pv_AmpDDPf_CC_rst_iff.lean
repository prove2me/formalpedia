-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.rst_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:33:28.397012+00:00
-- url     : https://prove2.me/submissions/e3e833fa-098b-42c9-89fd-bc8600ab22b1

import Definitions.hex_31.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_ClosedExistsOfCompact
import Definitions.hex_7e.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_EtEquiv
import Theorems.hex_b0.hex_8d.Thm_Formalism_FourierDecayAlt_P_stabilizer_split
import Theorems.hex_15.hex_b4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_uh_isUnit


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
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hstd : Std k r z z') (hpos : PosPt k r z z' γ)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : g ∈ Rst k r z z' γ ↔ g ∈ RStab k r γ := by
  have hγu : IsUnit γ.det := uh_isUnit hpos.1
  rw [(Formalism.FourierDecayAlt.P.stabilizer_split k r z z' γ hstd hpos).2.1]
  constructor
  · rintro ⟨hg, n, hn, rfl⟩
    refine ⟨hg, ?_⟩
    have : γ⁻¹ * (γ * n * γ⁻¹) * γ = n := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hγu, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hγu, Matrix.one_mul]
    rw [this]; exact hn
  · rintro ⟨hg, hg'⟩
    refine ⟨hg, _, hg', ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hγu, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hγu, Matrix.one_mul]
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
