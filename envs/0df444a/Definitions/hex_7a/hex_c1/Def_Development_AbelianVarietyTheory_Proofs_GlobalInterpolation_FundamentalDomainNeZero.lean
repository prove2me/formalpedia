-- Prove2me | Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:00:25.124651+00:00
-- url     : https://prove2.me/theorems/7ac1b095-be7a-5df3-8b69-ab6b4d96f726
-- title:
--   Fundamental Domain Ne Zero
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
def IsChoice {α : Type} (T : (α → Prop) → Prop) : Prop :=
  ∃ S : Set α, (∀ K, T K ↔ T (fun _ => True) ∧ ∀ f ∈ S, K f) ∧ (T (fun _ => True) → S.Nonempty)
section Stab
variable {P Q P' Q' : ℕ}
end Stab
section Arch
variable {P Q P' Q' : ℕ} {T : Type}
end Arch
end GlobalTheory.UnfoldingCompare


