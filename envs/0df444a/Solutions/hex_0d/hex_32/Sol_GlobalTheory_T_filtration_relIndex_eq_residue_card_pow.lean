-- Prove2me | solution 1 for GlobalTheory.T.filtration_relIndex_eq_residue_card_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:23.454563+00:00
-- url     : https://prove2.me/submissions/f6dccf69-caac-401d-a0db-0617f54dc3b7

import Mathlib
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_8d.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPowStatement
import Theorems.hex_d0.hex_44.Thm_GlobalTheory_CompanionTheory_IwJac_relIndex_filt_succ
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x → ∀ d : ℕ, (filt ϖ x (d + 1)).relIndex (filt ϖ x d) = Nat.card 𝓀[k] ^ ∑ p ∈ diagPairs n d, (x p.1 - x p.2).toNat := by
  first | exact @GlobalTheory.CompanionTheory.IwJac.relIndex_filt_succ | exact GlobalTheory.CompanionTheory.IwJac.relIndex_filt_succ | (intros; apply GlobalTheory.CompanionTheory.IwJac.relIndex_filt_succ <;> assumption)
end _root_.GlobalTheory.T
