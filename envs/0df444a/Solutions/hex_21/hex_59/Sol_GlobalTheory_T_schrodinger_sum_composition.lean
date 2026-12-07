-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_sum_composition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:30.395368+00:00
-- url     : https://prove2.me/submissions/5fe00bd6-7d69-4472-b027-dca332d71df1

import Mathlib
import Definitions.hex_86.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSumComposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSumCompositionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9a.hex_35.Thm_GlobalTheory_schr_block_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]
    (a b c a' b' c' : (κ → R) × (κ → R)),
    (∀ φ : (κ → R) → ℂ, GlobalTheory.WeilM.schr ψ a φ = GlobalTheory.WeilM.schr ψ b (GlobalTheory.WeilM.schr ψ c φ)) →
    (∀ φ : (κ → R) → ℂ, GlobalTheory.WeilM.schr ψ a' φ = GlobalTheory.WeilM.schr ψ b' (GlobalTheory.WeilM.schr ψ c' φ)) →
    ∀ Φ : (κ ⊕ κ → R) → ℂ,
      GlobalTheory.WeilM.schr ψ (Sum.elim a.1 a'.1, Sum.elim a.2 (-a'.2)) Φ =
        GlobalTheory.WeilM.schr ψ (Sum.elim b.1 0, Sum.elim b.2 0)
          (GlobalTheory.WeilM.schr ψ (Sum.elim 0 b'.1, Sum.elim 0 (-b'.2))
            (GlobalTheory.WeilM.schr ψ (Sum.elim c.1 c'.1, Sum.elim c.2 (-c'.2)) Φ)) := by
  first | exact @GlobalTheory.schr_block_factor | exact GlobalTheory.schr_block_factor | (intros; apply GlobalTheory.schr_block_factor <;> assumption)
end _root_.GlobalTheory.T
