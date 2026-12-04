-- Prove2me | solution 1 for Formalism.L2.Forms.exists_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:10:04.935112+00:00
-- url     : https://prove2.me/submissions/c2d1adab-fc74-4f61-90b2-883d2b6c42dc

import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Theorems.hex_05.hex_9e.Thm_Formalism_L2_Forms_blkRow_mem
import Theorems.hex_d2.hex_06.Thm_Formalism_L2_Forms_fnOf_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix
namespace Formalism.L2.Forms
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ)
    (M M' : ι → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det) (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (hP : P ∈ CSpan lam) : ∃ Q ∈ CSpan lam, fnOf G s M' P = fnOf G s M Q := by
  refine ⟨_, ?_, fnOf_change G s M M' hM P⟩
  exact Submodule.smul_mem _ _ (blkRow_mem _ _ hP)
end Formalism.L2.Forms
