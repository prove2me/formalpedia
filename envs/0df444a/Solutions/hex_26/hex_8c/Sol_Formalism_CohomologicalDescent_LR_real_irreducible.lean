-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.real_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:14.41258+00:00
-- url     : https://prove2.me/submissions/de7d41e4-301a-495e-811a-97ff9f1ecce1

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_0d.hex_38.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_of_weight_holds
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
import Theorems.hex_0b.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt_anti
import Theorems.hex_06.hex_4c.Thm_Formalism_CohomologicalDescent_LR_der_comm
import Theorems.hex_0f.hex_37.Thm_Formalism_CohomologicalDescent_LR_hw_rowHom
import Theorems.hex_2c.hex_b4.Thm_Formalism_CohomologicalDescent_LR_real_weight
import Theorems.hex_43.hex_43.Thm_Formalism_CohomologicalDescent_LR_top_of_stable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end Formalism.CohomologicalDescent.LR
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution : RealIrred := by
  intro p q w lam2 ha hb Z hZ hst hne h hh
  have hanti := LD.ld_blockWt_anti p q w lam2 ha hb
  let SZ : HidaSetting ℚ (VQ p q w lam2) (Fin p) (Fin q) :=
    { E := EV p q w lam2
      comm := EV_comm p q w lam2
      W := Z
      w := (w : ℚ)
      kill := fun α a u hu => ((mem_orthogonal_frame_iff p q w lam2 u).1 (hZ hu)).1 α a
      scal := fun α β u hu => ((mem_orthogonal_frame_iff p q w lam2 u).1 (hZ hu)).2 α β
      stab := hst }
  have hgen : Generated SZ := by
    intro U hW hU
    refine top_of_stable p q w lam2 ha hb U hU ?_
    intro h0
    apply hne
    rw [eq_bot_iff, ← h0]
    exact hW
  have hwt : h ∈ SZ.wt fun a => (LD.blockWt p q w lam2 (idx p q a) : ℤ) := by
    have := (real_weight p q w lam2 h (LD.blockWt p q w lam2)).1 (by rw [hh]; exact hw_rowHom _ hanti)
    exact this
  have hsum : ∑ α : Fin p, ((LD.blockWt p q w lam2 (idx p q (Sum.inl α)) : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
      (Fintype.card (Fin p) : ℤ) * (w : ℤ) := by
    have hval : ∀ γ : Fin p, LD.blockWt p q w lam2 (idx p q (Sum.inl γ)) = w := fun γ => Fin.append_left _ _ γ
    simp [hval]
  have h1 := depth_of_weight_holds ℚ (VQ p q w lam2) (Fin p) (Fin q) SZ w 0 rfl hgen _ h hwt hsum
  rw [(depth_span_holds ℚ (VQ p q w lam2) (Fin p) (Fin q) SZ).1] at h1
  exact h1
