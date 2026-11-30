-- Prove2me | Definitions.hex_36.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionProductBlockRenamingEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:12:08.471553+00:00
-- url     : https://prove2.me/theorems/36107103-1828-5b1a-a2c8-c35dd565f313
-- title:
--   Parabolic Induction Product Block Renaming Equiv
-- statement:
--   Definitions and structural lemmas for Parabolic Induction Product Block Renaming Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParabolicInductionProductBlockRenamingEquiv.lean

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.SmGL.BlockRename
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {γ γ' n : Type} [Fintype γ] [LinearOrder γ] [Fintype γ'] [LinearOrder γ'] [Fintype n] [DecidableEq n]
  {f : γ' → γ} {m : γ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
def kappa (hf : StrictMono f) (hs : Function.Surjective f) (X : γ → Type) [∀ c, AddCommGroup (X c)]
    [∀ c, Module ℂ (X c)] : (⨂[ℂ] c, X c) ≃ₗ[ℂ] ⨂[ℂ] c', X (f c') :=
  PiTensorProduct.reindex ℂ X (Equiv.ofBijective f ⟨hf.injective, hs⟩).symm
end GlobalTheory.SmGL.BlockRename
namespace GlobalTheory.SmGL.BlockRename
end GlobalTheory.SmGL.BlockRename


