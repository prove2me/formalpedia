-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.gramIn_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:15.592878+00:00
-- url     : https://prove2.me/submissions/a8f3e351-d817-4bb8-a6e2-099ae78e4547

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_f3.hex_60.Thm_GlobalTheory_FlagBasis_GramLift_col_mem
import Theorems.hex_48.hex_4a.Thm_GlobalTheory_FlagBasis_GramLift_Z_of_eq
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_FlagBasis_GramLift_Z_symm
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_FlagBasis_GramLift_idem_sum
import Theorems.hex_d0.hex_5d.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_mem
import Theorems.hex_ea.hex_0d.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_gram
import Theorems.hex_7d.hex_d6.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_add_left
import Theorems.hex_ea.hex_d1.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_sub_right
import Theorems.hex_c6.hex_46.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Qs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution : ∀ (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)), IsRefFrame I g e0 f0 z0 bw bwd ew → I.n = 2 * ρ + k + 1 →
    ∀ β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F), IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β →
      ZMod' I g (1 - ew - sigA I ew) ∧
        (∀ i j, ZMod' I g (gramIn I β i j - flagGram (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) I.n ρ k i j)) := by
  intro I g ρ k e0 f0 z0 bw bwd ew hR hn β hL
  refine ⟨idem_sum I g hR.1.2.1 hR.2.2.1.1 hR.2.2.2.2.1.2.2.1 hR.2.2.2.2.1.2.2.2, fun i j => ?_⟩
  have h0 := flagVec_gram hR hn i j
  have hi0 : i.val < 2 * ρ + k + 1 := by have := i.isLt; omega
  have h1 := Z_symm I g (mL_Qs I g (col_mem I hL.1 j) (hL.2 i))
  have h2 : ZMod' I g (hA I _ _) := mL_Qs I g (flagVec_mem hR i hi0) (hL.2 j)
  rw [hA_sub_right] at h2
  have h3 := hA_add_left I ((fun l => (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) l i) - flagVec e0 f0 z0 bw bwd i.val)
    (flagVec e0 f0 z0 bw bwd i.val) (fun l => (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) l j)
  rw [sub_add_cancel] at h3
  refine Z_of_eq I g ?_ (Z_add I g (Z_add I g h1 h2) h0)
  unfold gramIn
  rw [h3]; ring
end GlobalTheory.FlagBasis.GramLift
