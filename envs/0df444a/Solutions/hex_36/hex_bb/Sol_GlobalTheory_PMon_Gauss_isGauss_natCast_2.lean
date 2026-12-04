-- Prove2me | solution 2 for GlobalTheory.PMon.Gauss.isGauss_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:37:55.698516+00:00
-- url     : https://prove2.me/submissions/884e8c7a-a6be-43fd-9131-d3aab747771d

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
import Definitions.hex_71.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisUnique
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_GaussSlope_gauss_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open Filter Topology
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PMon.Gauss
theorem _root_.solution {ρ : ℝ} (hρ : 0 ≤ ρ) {N : Formalism.Per.Acris l → ℝ} (hN : IsGauss l ρ N) :
    N (l : Formalism.Per.Acris l) = ρ := by
  rw [← map_natCast (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.Acris l)) l, hN.2.2.2.2]
  exact GlobalTheory.GaussSlope.gauss_l l hρ
end GlobalTheory.PMon.Gauss
