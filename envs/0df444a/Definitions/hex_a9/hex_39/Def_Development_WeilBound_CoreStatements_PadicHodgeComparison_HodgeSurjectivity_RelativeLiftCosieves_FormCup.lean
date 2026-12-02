-- Prove2me | Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:46:19.444783+00:00
-- url     : https://prove2.me/theorems/a939e0d2-6a5c-51fa-8374-75b6fea2ba2a
-- title:
--   Form Cup
-- statement:
--   Definitions and structural lemmas for Form Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Theorems.hex_d8.hex_1f.Thm_CrystallineSemistableComparison_Pb_pdPow_eq
import Theorems.hex_d7.hex_69.Thm_GlobalTheory_CompanionTheory_GrForm_ev_nat
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_LogCris_Thick_J_le_pdPow_one
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
theorem prod_mem_pdPow {b : Base} {L : b.Fun} (T : Thick L) : ∀ (n : ℕ) (f : Fin n → T.B), (∀ k, f k ∈ T.J) →
    ∏ k, f k ∈ T.pdPow n
  | 0, f, _ => by rw [Fin.prod_univ_zero, T.pdPow_zero]; trivial
  | n + 1, f, hf => by
    rw [Fin.prod_univ_succ, Pb.pdPow_eq]
    have := dividedPowerFiltration_mul T.δ 1 n (T.J_le_pdPow_one (hf 0)) (prod_mem_pdPow T n _ fun k => hf k.succ)
    rwa [Nat.add_comm] at this
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}
theorem lift_sub_mem (Λ : Lifts q V) {T T' : (inU q V).FullSubcategory} (f : T ⟶ T') (g : Sec q V) :
    f.hom.φ (Λ.v T g) - Λ.v T' g ∈ T'.obj.J := by
  rw [← Ideal.Quotient.eq, Λ.hv T' g]
  have e : Ideal.Quotient.mk T'.obj.J (f.hom.φ (Λ.v T g)) =
      Ideal.quotientMap T'.obj.J f.hom.φ f.hom.hle (Ideal.Quotient.mk T.obj.J (Λ.v T g)) := rfl
  rw [e, Λ.hv T g]
  exact (GlobalTheory.CompanionTheory.GrForm.ev_nat f.hom T.property T'.property g).symm
def lv (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (i : Fin (n + 1)) (x : Sec q V) :
    (s.obj (Fin.last n)).obj.B :=
  (s.map (homOfLE (Fin.le_last i))).hom.φ (Λ.v _ x)
theorem lv_sub_mem (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (i : Fin (n + 1))
    (x : Sec q V) : lv Λ s i x - Λ.v _ x ∈ (s.obj (Fin.last n)).obj.J :=
  lift_sub_mem Λ _ x
theorem lv_diff_mem (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (i j : Fin (n + 1))
    (x : Sec q V) : lv Λ s i x - lv Λ s j x ∈ (s.obj (Fin.last n)).obj.J := by
  have := sub_mem (lv_sub_mem Λ s i x) (lv_sub_mem Λ s j x)
  rwa [sub_sub_sub_cancel_right] at this
theorem form_eq (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (x₀ : Sec q V)
    (x : Fin n → Sec q V) :
    Λ.form x₀ x s = Λ.v _ x₀ * ∏ k : Fin n, (lv Λ s k.succ (x k) - lv Λ s k.castSucc (x k)) := rfl
theorem form_mem (Λ : Lifts q V) {n : ℕ} (s : ComposableArrows (inU q V).FullSubcategory n) (x₀ : Sec q V)
    (x : Fin n → Sec q V) : Λ.form x₀ x s ∈ (s.obj (Fin.last n)).obj.pdPow n := by
  rw [form_eq]
  exact Ideal.mul_mem_left _ _ (prod_mem_pdPow _ n _ fun k => lv_diff_mem Λ s _ _ _)
end CrystallineSemistableComparison.Onto.FormCupProduct
namespace CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}
end CrystallineSemistableComparison.Onto.FormCupProduct
namespace CrystallineSemistableComparison.Onto
open Pb HT FormCupProduct
end CrystallineSemistableComparison.Onto


