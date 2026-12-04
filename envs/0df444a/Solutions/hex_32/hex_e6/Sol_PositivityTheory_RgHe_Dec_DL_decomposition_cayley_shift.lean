-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.DL.decomposition_cayley_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:51:04.825485+00:00
-- url     : https://prove2.me/submissions/5562648e-841c-494e-b5b6-0ecf3d3e0785

import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_d8.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
import Theorems.hex_55.hex_e1.Thm_PositivityTheory_RgHe_Dec_DL_decomposition_unitary_shift
import Theorems.hex_a4.hex_b3.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_shift
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec PositivityTheory.RgHe.Dec.DL
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA PositivityTheory.UnitaryDecomposition.DecB PositivityTheory.UnitaryDecomposition BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace PositivityTheory.RgHe.Dec.DL
theorem _root_.solution (hk : 1 ≤ k) (lam : Fin (2 * r + k + 1) → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Mx k r → (H →L[ℂ] H)) {P : Mx k r} (hP : IsCayleyU k r ε P) (hl : IsHCParam lam) (hπ : Formalism.MainNotions.S.IsDS ε lam π)
    (hg : Formalism.QuantumDeterminants.GapAtLeast ε lam (200 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) :
    ∃ X : Dec ε lam π, X.S = univ.filter (fun s => IsHCParam (shift true lam s)) ∧
      ∀ s, X.κ s = (lam s : ℂ) + (((2 * r + k + 1 : ℕ) : ℂ) - 1) / 2 := by
  haveI : CompleteSpace H := hπ.1
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.1.1
  let R : Rep k r := { H := H, σ := fun g => π (P * g * P⁻¹) }
  have hπe : (fun g => R.σ (P⁻¹ * g * P)) = π := funext fun g => by
    show π (P * (P⁻¹ * g * P) * P⁻¹) = π g
    rw [Matrix.mul_assoc P⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hPu, Matrix.mul_nonsing_inv_cancel_right _ _ hPu]
  have hR : R.IsDS ε lam := ⟨hl, P, hP, by rw [hπe]; exact hπ⟩
  exact decomposition_unitary_shift hk lam (mkU R hR) π hP hπe hR hg
end PositivityTheory.RgHe.Dec.DL
