-- Prove2me | solution 1 for GlobalTheory.T.scaledKoszulTestFamily_hasDerivAt_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:48:01.82113+00:00
-- url     : https://prove2.me/submissions/a183555f-98ca-46d7-b261-dae19d26f00c

import Mathlib
import Definitions.hex_7b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScale
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledKoszulTestFamilyHasDerivAtScaleStatement
import Theorems.hex_0d.hex_07.Thm_GlobalTheory_PsCo_HomotDeriv_famF_hasDerivAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (ε : Fin n → Bool) (G : ℝ → ℝ) (p : ℕ → GlobalTheory.PsCo.Pc1.Poly n) (q : GlobalTheory.PsCo.Pc1.Mode ε → ℕ → GlobalTheory.PsCo.Pc1.Poly n), ContDiff ℝ (⊤ : ℕ∞) G → GlobalTheory.PsCo.Pc1.IsKoszul ε p q → ∀ t : ℝ, 0 < t → ∀ g : GlobalTheory.PsCo.Pc1.Mat n, HasDerivAt (fun s : ℝ => GlobalTheory.PsCo.Pc1.famF ε G p s g) (((t⁻¹ : ℝ) : ℂ) * ∑ x : GlobalTheory.PsCo.Pc1.Mode ε, ∑ j ∈ Finset.range (GlobalTheory.PsCo.Pc1.nMode ε + 1), GlobalTheory.PsCo.Pc1.adBas ε (Matrix.single x.1.2 x.1.1 1) (iteratedDeriv (j + 1) (fun y => G (t * y))) (q x j) g) t := by
  first | exact @GlobalTheory.PsCo.HomotDeriv.famF_hasDerivAt | exact GlobalTheory.PsCo.HomotDeriv.famF_hasDerivAt | (intros; apply GlobalTheory.PsCo.HomotDeriv.famF_hasDerivAt <;> assumption)
end _root_.GlobalTheory.T
