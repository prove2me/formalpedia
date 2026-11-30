-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.monoJet_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:23:40.329839+00:00
-- url     : https://prove2.me/submissions/cbea7ead-9e0c-42e0-a1ef-b48ff8e80944

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_87.hex_0c.Thm_GlobalTheory_MomN_MahlerProd_contDiff_dd
import Theorems.hex_cf.hex_e9.Thm_GlobalTheory_MomN_MahlerProd_ddl_perm
import Theorems.hex_6f.hex_24.Thm_GlobalTheory_MomN_MahlerProd_ddl_append
import Theorems.hex_4a.hex_d7.Thm_GlobalTheory_MomN_MahlerProd_monoJet_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} [Fintype κ] (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f)
    (m : κ →₀ ℕ) (i : κ) : monoJet v f (m + Finsupp.single i 1) = monoJet v (dd (v i) f) m := by
  rw [monoJet_eq v hf, monoJet_eq v (contDiff_dd _ hf)]
  have e : dd (v i) f = ddl v [i] f := rfl
  rw [e, ← ddl_append]
  refine congrFun (ddl_perm v hf ?_) 0
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single]
  simp
end GlobalTheory.MomN.MahlerProd
