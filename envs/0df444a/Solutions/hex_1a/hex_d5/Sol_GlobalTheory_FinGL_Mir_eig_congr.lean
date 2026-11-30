-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.eig_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:18.092318+00:00
-- url     : https://prove2.me/submissions/003c96f0-51a6-430a-b172-66cfb488b35b

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_4d.hex_d4.Thm_GlobalTheory_FinGL_Mir_mem_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V F : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Field F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (τ : Representation ℂ G V) {S S' : Set G} {χ χ' : G → ℂ} (hS : ∀ g, g ∈ S ↔ g ∈ S')
    (h : ∀ g ∈ S, χ g = χ' g) : eig τ S χ = eig τ S' χ' := by
  ext v
  rw [mem_eig, mem_eig]
  constructor
  · intro hv g hg
    rw [hv g ((hS g).2 hg), h g ((hS g).2 hg)]
  · intro hv g hg
    rw [hv g ((hS g).1 hg), h g hg]
end GlobalTheory.FinGL.Mir
