-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppFrameW.rep_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:25:51.862924+00:00
-- url     : https://prove2.me/submissions/dbc5faf1-7c89-4dd9-8e13-82921f737648

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Theorems.hex_c8.hex_c2.Thm_Formalism_L2_SG_Pf_RedBasicsPf_coords
import Theorems.hex_fd.hex_0a.Thm_Formalism_L2_SG_Pf_RedBasicsPf_val_sub
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}
namespace Formalism.L2.SG.Pf.KppFrameW
theorem _root_.solution (hp : p.Prime) (hcard : Nat.card (𝓞 I.E ⧸ w.asIdeal) = p) {b : Fin m → Fin I.n → I.E}
    (hb : IsRedBasis0 I w b) {v : Fin I.n → I.E ⊗[I.F] Af I.F} (hv : v ∈ I.Lf) :
    ∃ a, RepV w p (fun j => iv I (b j)) v a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := coords I w hp hcard hb hv
  refine ⟨fun j => (c j : ZMod p), ?_⟩
  have h2 : ∑ j, (c j : I.E ⊗[I.F] Af I.F) • iv I (b j) -
      ∑ j, ((((c j : ℤ) : ZMod p).val : ℕ) : I.E ⊗[I.F] Af I.F) • iv I (b j) ∈ Lq I w := by
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    have := neg_mem (val_sub I w hp hcard (hb.1 j) (c j))
    rwa [neg_sub] at this
  have := add_mem hc h2
  show v - _ ∈ _
  convert this using 1
  abel
end Formalism.L2.SG.Pf.KppFrameW
