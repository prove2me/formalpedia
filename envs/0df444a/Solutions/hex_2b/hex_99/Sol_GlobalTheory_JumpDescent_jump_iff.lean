-- Prove2me | solution 1 for GlobalTheory.JumpDescent.jump_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:22:23.414062+00:00
-- url     : https://prove2.me/submissions/abbdbf33-01b4-4ac0-90ea-f984726732b0

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Theorems.hex_e0.hex_b7.Thm_GlobalTheory_JumpDescent_de_rham_jump_iff_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.JumpDescent
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' LL : FinExt l) (h : K.1 ≤ K'.1)
    (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (u : ℤ),
    (DdR (P.PD K') (Y.ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := ↥LL.1) (V := Y.V) (u + 1) ≠
      DdR (P.PD K') (Y.ρ.comp (Subgroup.inclusion (GK_le h))) ⊓
        FilV (P.PD K') (LL := ↥LL.1) (V := Y.V) u) ↔
    (DdR (P.PD K) Y.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := Y.V) (u + 1) ≠
      DdR (P.PD K) Y.ρ ⊓ FilV (P.PD K) (LL := ↥LL.1) (V := Y.V) u) :=
  fun _ _ P _ _ _ h Y u => de_rham_jump_iff_extension P h Y.ρ u
end GlobalTheory.JumpDescent
