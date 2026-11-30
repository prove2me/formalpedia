-- Prove2me | solution 1 for GlobalTheory.NewPrime.DualClass.card_le_of_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:59:05.181762+00:00
-- url     : https://prove2.me/submissions/1113af67-18a7-4fb6-995d-889b21fcab5f

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_11.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualSelmerClassFromCoeffsKilledByMulStatement
import Definitions.hex_d9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualSelmerClassNotKilled
import Theorems.hex_a5.hex_a1.Thm_GlobalTheory_NewPrime_DualClass_chr_injective
import Theorems.hex_57.hex_16.Thm_GlobalTheory_NewPrime_DualClass_card_addChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.DualClass
namespace GlobalTheory.NewPrime.DualClass
theorem _root_.solution {n : ℕ} [NeZero n] {B B' : Type} [AddCommGroup B] [AddCommGroup B'] [Finite B]
    (P : B →+ B' →+ ZMod n) (h : ∀ y', (∀ y, P y y' = 0) → y' = 0) : Nat.card B' ≤ Nat.card B := by
  rw [← card_addChar B]
  exact Nat.card_le_card_of_injective _ (chr_injective P h)
end GlobalTheory.NewPrime.DualClass
