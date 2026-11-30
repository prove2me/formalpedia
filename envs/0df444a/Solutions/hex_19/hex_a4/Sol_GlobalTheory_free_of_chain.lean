-- Prove2me | solution 1 for GlobalTheory.free_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:14:46.034128+00:00
-- url     : https://prove2.me/submissions/3aad6073-1f3a-4c71-9e21-c17bd841b7dd

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_7a.hex_e8.Thm_GlobalTheory_GenericFreeness_hasBasisAway_of_free
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_fb.hex_7c.Thm_GlobalTheory_free_quotient_of_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory
theorem _root_.solution (F : ℕ → Submodule R M) (hF : Monotone F) (htop : ⨆ d, F d = ⊤)
    (h0 : Module.Free R (F 0))
    (h : ∀ d, Module.Free R (F (d + 1) ⧸ (F d).submoduleOf (F (d + 1)))) :
    Module.Free R M := by
  haveI := free_quotient_of_chain F hF htop h
  have h1 := (hasBasisAway_of_free (M := M ⧸ F 0) (1 : R)).comap (F 0).mkQ (mkQ_surjective _)
  rw [ker_mkQ] at h1
  have h2 := HasBasisAway.map (a := 1) (F 0).subtype ⊥ (by
    rw [comap_bot, ker_subtype]
    exact hasBasisAway_of_free 1)
  rw [range_subtype, bot_sup_eq] at h2
  exact (h2.trans bot_le le_top h1).free
end GlobalTheory
