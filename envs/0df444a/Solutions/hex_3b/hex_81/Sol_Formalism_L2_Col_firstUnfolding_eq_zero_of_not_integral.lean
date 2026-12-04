-- Prove2me | solution 1 for Formalism.L2.Col.firstUnfolding_eq_zero_of_not_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:33:16.539066+00:00
-- url     : https://prove2.me/submissions/1c8453c6-a674-4c32-b773-1be05c0188a9

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_10.hex_02.Thm_Formalism_L2_Col_scaledEntry_unipotentExtension
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K L : Type} [Field E] [NumberField E] [Field K] [CharZero K] [Field L] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c : ℕ} (hc' : c' = c + 1) (Ψ : Loc.SF E K (n' + c') (n + c))
    (hsupp : ∀ y, Ψ y ≠ 0 → ∀ l s, l < n + c → s < n' + c' → IntAt P (ocbBEnt n' n q y l s))
    (psi : E → K) (vals : Finset E) (wt : K) (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (hx : ¬ ocbXInt P xj) :
    Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Ψ xj = 0 := by
  subst hc'
  unfold Loc.E1
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  have h0 : Ψ (Loc.xx1 xj t) = 0 := by
    by_contra hne
    apply hx
    intro l s hl hs
    have h1 := hsupp _ hne l s (by omega) (by omega)
    rw [scaledEntry_unipotentExtension xj t (by omega) (by omega), dif_neg (fun hf => by unfold Loc.IsFree at hf; omega),
      if_pos hs, if_pos hl] at h1
    exact h1
  rw [h0, zero_mul]
end Formalism.L2.Col
