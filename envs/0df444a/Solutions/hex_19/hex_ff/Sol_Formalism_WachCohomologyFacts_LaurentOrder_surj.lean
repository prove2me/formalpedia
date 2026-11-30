-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:42.153897+00:00
-- url     : https://prove2.me/submissions/b99b3270-57b0-4be1-8603-75199214e40a

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c8.hex_22.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_zero
import Theorems.hex_45.hex_97.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_add
import Theorems.hex_f1.hex_c8.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_sub
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono
import Theorems.hex_9a.hex_b0.Thm_Formalism_WachCohomologyFacts_LaurentOrder_eq_zero_of_ord_all
import Theorems.hex_69.hex_9d.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___cont_365264b1d5a8
import Theorems.hex_47.hex_7f.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_add
import Theorems.hex_c0.hex_ee.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_sub
import Theorems.hex_6d.hex_b6.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_zero
import Theorems.hex_db.hex_71.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_zero
import Theorems.hex_e3.hex_d2.Thm_Formalism_WachCohomologyFacts_LaurentOrder_XS_add
import Theorems.hex_ae.hex_a2.Thm_Formalism_WachCohomologyFacts_LaurentOrder_Gam_pres
import Theorems.hex_7f.hex_5c.Thm_Formalism_WachCohomologyFacts_LaurentOrder_surj_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution [CharP k ℓ] (hℓ : 5 ≤ ℓ) {a : ℤ} (ha : ¬ (ℓ : ℤ) ∣ a - 1) {y : Fin n → LaurentSeries k}
    (hy : XS P (a + 1) y) : ∃ x, XS P a x ∧ Gam P g x - x = y := by
  have step : ∀ (N : ℕ) (S : Fin n → LaurentSeries k),
      (XS P a S ∧ XS P (a + 1 + N) (y - (Gam P g S - S))) →
      ∃ D : Fin n → LaurentSeries k, (∀ j, Ord (a + N - 1) (D j)) ∧
        (XS P a (S + D) ∧ XS P (a + 1 + (N + 1 : ℕ)) (y - (Gam P g (S + D) - (S + D)))) := by
    intro N S ⟨hS1, hS2⟩
    obtain ⟨D, hD1, hD2, hD3⟩ := surj_step P g hg hℓ ha (c := a + 1 + N) (by omega) hS2
    refine ⟨D, fun j => ?_, XS_add P hS1 hD1, ?_⟩
    · have := hD2 j; rwa [show a + 1 + (N : ℤ) - 2 = a + N - 1 by ring] at this
    · have e : y - (Gam P g (S + D) - (S + D)) = y - (Gam P g S - S) - (Gam P g D - D) := by
        rw [Gam_add]; abel
      rw [e, Nat.cast_succ, ← add_assoc]
      exact hD3
  choose! Dn hDn1 hDn2 using step
  let seq : ℕ → Fin n → LaurentSeries k := fun N => Nat.rec 0 (fun N S => S + Dn N S) N
  have seq_succ : ∀ N, seq (N + 1) = seq N + Dn N (seq N) := fun N => rfl
  have inv : ∀ N, XS P a (seq N) ∧ XS P (a + 1 + N) (y - (Gam P g (seq N) - seq N)) := by
    intro N
    induction N with
    | zero =>
      refine ⟨XS_zero P a, ?_⟩
      show XS P (a + 1 + ((0 : ℕ) : ℤ)) (y - (Gam P g 0 - 0))
      rw [Gam_zero, sub_zero, sub_zero, Nat.cast_zero, add_zero]
      exact hy
    | succ N ih => rw [seq_succ]; exact hDn2 N _ ih
  have diff : ∀ N M : ℕ, N ≤ M → ∀ j, Ord (a + N - 1) ((seq M - seq N) j) := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => intro j; rw [sub_self]; exact ord_zero _
    | succ M hNM ih =>
      intro j
      rw [seq_succ, show seq M + Dn M (seq M) - seq N = (seq M - seq N) + Dn M (seq M) by abel,
        Pi.add_apply]
      exact ord_add (ih j) (ord_mono (hDn1 M _ (inv M) j) (by omega))
  have agree : ∀ N M : ℕ, ∀ j, ∀ i : ℤ, i < a + N - 1 → i < a + M - 1 →
      (seq M j).coeff i = (seq N j).coeff i := by
    intro N M j i hN hM
    rcases le_total N M with h | h
    · have := diff N M h j i hN
      rwa [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at this
    · have := diff M N h j i hM
      rw [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at this
      exact this.symm
  let f : Fin n → ℤ → k := fun j i => (seq (Int.toNat (i - a + 2)) j).coeff i
  have hf0 : ∀ j i, i < a → f j i = 0 := fun j i hi => ((inv _).1 j).1 i hi
  have hbdd : ∀ j, BddBelow (Function.support (f j)) := by
    intro j
    refine ⟨a, fun i hi => ?_⟩
    by_contra h
    exact hi (hf0 j i (by omega))
  let xl : Fin n → LaurentSeries k := fun j => HahnSeries.ofSuppBddBelow (f j) (hbdd j)
  have close : ∀ (N : ℕ) j, Ord (a + N - 1) ((xl - seq N) j) := by
    intro N j i hi
    rw [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero]
    show f j i = _
    exact agree N _ j i hi (by omega)
  have hxl : XS P a xl := by
    intro j
    refine ⟨fun i hi => hf0 j i hi, ?_⟩
    apply eq_zero_of_ord_all
    intro t
    have hc := close (Int.toNat (ℓ * t - a + 1)) j
    have hψ := ψ_cont P (by omega) t (ord_mono hc (by omega))
    rw [Pi.sub_apply, map_sub, ((inv _).1 j).2, sub_zero] at hψ
    exact hψ
  refine ⟨xl, hxl, ?_⟩
  funext m
  rw [← sub_eq_zero]
  apply eq_zero_of_ord_all
  intro t
  set N := Int.toNat (t - a + 1)
  have e : (Gam P g xl - xl) m - y m =
      (Gam P g (xl - seq N) - (xl - seq N)) m - (y - (Gam P g (seq N) - seq N)) m := by
    rw [Gam_sub]; simp only [Pi.sub_apply]; abel
  rw [e]
  refine ord_mono (ord_sub (Gam_pres P g hg (by omega) (close N) m)
    (ord_mono ((inv N).2 m).1 (by omega))) (by omega)
end Formalism.WachCohomologyFacts.LaurentOrder
