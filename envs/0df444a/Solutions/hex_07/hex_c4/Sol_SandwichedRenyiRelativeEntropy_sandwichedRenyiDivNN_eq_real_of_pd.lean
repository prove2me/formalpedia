-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_eq_real_of_pd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:41:35.655079+00:00
-- url     : https://prove2.me/submissions/0e230131-6b3f-4bb6-92f1-95684404d740

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Theorems.hex_56.hex_c6.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_pdSetLM
import Theorems.hex_fe.hex_48.Thm_SandwichedRenyiRelativeEntropy_suppLE_of_pdSetLM_right


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα : 0 < α) {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    sandwichedRenyiDivNN α ρ σ = (sandwichedRenyiDiv α ρ σ : EReal) := by
  have hsupp := suppLE_of_pdSetLM_right ρ hσ
  have hQ := sandwichedQuasi_re_ne_zero_of_pdSetLM hα hρ hσ
  unfold sandwichedRenyiDivNN
  rw [if_neg]
  rintro (⟨_, h⟩ | ⟨_, _, h⟩)
  · exact h hsupp
  · exact hQ h
end SandwichedRenyiRelativeEntropy
