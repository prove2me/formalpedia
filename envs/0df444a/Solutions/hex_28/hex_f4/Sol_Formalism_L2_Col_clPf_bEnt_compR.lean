-- Prove2me | solution 1 for Formalism.L2.Col.clPf_bEnt_compR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:52:58.248985+00:00
-- url     : https://prove2.me/submissions/e4b8a008-136a-40fc-b867-d66b8731c782

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_48.hex_43.Thm_Formalism_L2_Col_ocbS_atN_comp
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {n' c' n c : ℕ} (y : HomE E (n' + c') (n + c)) (κ : Sp E (n' + c') →ₗ[E] Sp E (n' + c'))
    {l s : ℕ} (hl : l < n + c) (hs : s < n' + c') :
    ocbBEnt n' n q (y ∘ₗ κ) l s = ∑ m : Fin (n' + c'), ocbBEnt n' n q y l m.1 * ocbBEnt n' n' q κ m.1 s := by
  unfold ocbBEnt
  rw [ocbS_atN_comp y κ hl hs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : LocE.scE n' (fun i => i + 1) s - LocE.scE n (fun i => i + 1) l =
      (LocE.scE n' (fun i => i + 1) m.1 - LocE.scE n (fun i => i + 1) l) +
        (LocE.scE n' (fun i => i + 1) s - LocE.scE n' (fun i => i + 1) m.1) := by ring
  rw [e, zpow_add₀ hq0]
  ring
end Formalism.L2.Col
