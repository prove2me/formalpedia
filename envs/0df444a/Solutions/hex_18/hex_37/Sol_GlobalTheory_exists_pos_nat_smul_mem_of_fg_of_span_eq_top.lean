-- Prove2me | solution 1 for GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:05:53.208913+00:00
-- url     : https://prove2.me/submissions/60713163-c2c1-4dff-b9ee-8320a56585b6

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_d8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenExists
import Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLattice
import Theorems.hex_a3.hex_59.Thm_GlobalTheory_DenominatorExistence_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)),
      Λ'.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ →
        ∃ n : ℕ, 0 < n ∧ ∀ v ∈ Λ', (n : E) • v ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.DenominatorExistence.main
  | exact _root_.GlobalTheory.DenominatorExistence.main
  | (apply _root_.GlobalTheory.DenominatorExistence.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.DenominatorExistence.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.DenominatorExistence.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.DenominatorExistence.main ..)
end GlobalTheory
