-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.evX_Qp_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:33.846268+00:00
-- url     : https://prove2.me/submissions/3821b880-4a18-4cf7-9ac8-51ee27b3a472

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_dd.hex_19.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_unitary_of_mem
import Theorems.hex_ed.hex_9b.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_Qp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {w : Matrix (Fin m) (Fin m) ℂ} (hw : w ∈ Formalism.REAL.Kset ε) (i j : Fin n) (x : Fin m → Fin n → ℂ) :
    evX (Qp ε i j) (act w x) = evX (Qp ε i j) x := by
  have hJ : wᴴ * Matrix.diagonal (sgn ε) * w = Matrix.diagonal (sgn ε) := by
    have h2 : w * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * w := hw.2
    have hd : Formalism.REAL.Jm ε = Matrix.diagonal (sgn ε) := rfl
    rw [hd] at h2
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, unitary_of_mem ε hw, Matrix.one_mul]
  have hcol : ∀ l, (fun b => act w x b l) = w *ᵥ fun b => x b l := fun l => rfl
  rw [evX_Qp, evX_Qp, hcol, hcol, Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, hJ]
end PositivityTheory.Rg.Sw.FFTSteps.CA
