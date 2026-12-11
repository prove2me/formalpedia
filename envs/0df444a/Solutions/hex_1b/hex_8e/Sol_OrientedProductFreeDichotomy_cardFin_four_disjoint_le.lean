-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_four_disjoint_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:06:48.930623+00:00
-- url     : https://prove2.me/submissions/37a42866-83ad-4b99-b6df-d00cf6b29312

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_b9.hex_bc.Thm_OrientedProductFreeDichotomy_cardFin_disjoint_add
import Theorems.hex_8f.hex_58.Thm_OrientedProductFreeDichotomy_cardFin_le_n

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (A B C D : Fin n → Bool)
    (hAB : ∀ x : Fin n, A x = true → B x = false)
    (hAC : ∀ x : Fin n, A x = true → C x = false)
    (hAD : ∀ x : Fin n, A x = true → D x = false)
    (hBC : ∀ x : Fin n, B x = true → C x = false)
    (hBD : ∀ x : Fin n, B x = true → D x = false)
    (hCD : ∀ x : Fin n, C x = true → D x = false) :
    cardFin A + cardFin B + cardFin C + cardFin D ≤ n := by
  have h1 := cardFin_disjoint_add A B hAB
  have hAB_C : ∀ x : Fin n, (A x || B x) = true → C x = false := by
    intro x hx
    cases ha : A x
    · rw [ha, Bool.false_or] at hx; exact hBC x hx
    · exact hAC x ha
  have h2 := cardFin_disjoint_add (fun x => A x || B x) C hAB_C
  have hABC_D : ∀ x : Fin n, ((A x || B x) || C x) = true → D x = false := by
    intro x hx
    cases hab : A x || B x
    · rw [hab, Bool.false_or] at hx; exact hCD x hx
    · cases ha : A x
      · rw [ha, Bool.false_or] at hab; exact hBD x hab
      · exact hAD x ha
  have h3 := cardFin_disjoint_add (fun x => (A x || B x) || C x) D hABC_D
  rw [h1] at h2
  rw [h2] at h3
  rw [← h3]
  exact cardFin_le_n (fun x => ((A x || B x) || C x) || D x)
