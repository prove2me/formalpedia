-- Prove2me | solution 1 for OrientedProductFreeDichotomy.dic_inv_pf_four_sets_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:44:08.835389+00:00
-- url     : https://prove2.me/submissions/e3b8f1d0-3a17-4a4f-92a3-968f9d08ce0c

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {A : Type} (Aops : AbGroupOps A) (z : A)
    (hz2 : Aops.mul z z = Aops.one) (S : A × Bool → Prop)
    (hInvPF : IsInvPF (dicOps Aops z hz2) S) (v : A) (hv : S (v, true)) :
    let U := fun a : A => S (a, false)
    let V := fun a : A => S (a, true)
    (∀ a : A, V a → ¬ V (Aops.mul z a)) ∧
    (∀ u : A, U u → ¬ V (Aops.mul v u)) ∧
    (∀ u : A, U u → ¬ V (Aops.mul v (Aops.inv u))) ∧
    (∀ v' u : A, V v' → U u → Aops.mul z v' ≠ Aops.mul v u) ∧
    (∀ v' u : A, V v' → U u → Aops.mul z v' ≠ Aops.mul v (Aops.inv u)) ∧
    (∀ u1 u2 : A, U u1 → U u2 → Aops.mul v u1 ≠ Aops.mul v (Aops.inv u2)) := by
  intro U V
  rcases hInvPF with ⟨hPF, hOri⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hOri (a, true) ha
  · intro u hu hvu
    have hprod := hPF (u, false) (v, true) hu hv
    change ¬ S (Aops.mul u v, true) at hprod
    rw [Aops.mul_comm u v] at hprod
    exact hprod hvu
  · intro u hu hvui
    exact hPF (v, true) (u, false) hv hu hvui
  · intro v' u hv' hu heq
    have hprod := hPF (v', true) (v, true) hv' hv
    change ¬ S (Aops.mul (Aops.mul v' (Aops.inv v)) z, false) at hprod
    have hcalc : Aops.mul (Aops.mul v' (Aops.inv v)) z = u := by
      calc Aops.mul (Aops.mul v' (Aops.inv v)) z
          = Aops.mul (Aops.mul z v') (Aops.inv v) := by
              rw [Aops.mul_comm (Aops.mul v' (Aops.inv v)) z, ← Aops.mul_assoc]
        _ = Aops.mul (Aops.mul v u) (Aops.inv v) := by rw [heq]
        _ = Aops.mul u (Aops.mul v (Aops.inv v)) := by
              rw [Aops.mul_comm v u, Aops.mul_assoc]
        _ = u := by rw [Aops.mul_inv, Aops.mul_one]
    rw [hcalc] at hprod
    exact hprod hu
  · intro v' u hv' hu heq
    have hprod := hPF (v, true) (v', true) hv hv'
    change ¬ S (Aops.mul (Aops.mul v (Aops.inv v')) z, false) at hprod
    have hcalc : Aops.mul (Aops.mul v (Aops.inv v')) z = u := by
      have h1 : Aops.mul z (Aops.mul v' u) = v := by
        calc Aops.mul z (Aops.mul v' u)
            = Aops.mul (Aops.mul z v') u := (Aops.mul_assoc z v' u).symm
          _ = Aops.mul (Aops.mul v (Aops.inv u)) u := by rw [heq]
          _ = v := by rw [Aops.mul_assoc, Aops.inv_mul, Aops.mul_one]
      have h2 : Aops.mul v (Aops.inv v') = Aops.mul z u := by
        calc Aops.mul v (Aops.inv v')
            = Aops.mul (Aops.mul z (Aops.mul v' u)) (Aops.inv v') := by rw [h1]
          _ = Aops.mul z (Aops.mul (Aops.mul u v') (Aops.inv v')) := by
                rw [Aops.mul_assoc, Aops.mul_comm v' u]
          _ = Aops.mul z (Aops.mul u (Aops.mul v' (Aops.inv v'))) := by
                rw [Aops.mul_assoc u v' (Aops.inv v')]
          _ = Aops.mul z u := by rw [Aops.mul_inv, Aops.mul_one]
      calc Aops.mul (Aops.mul v (Aops.inv v')) z
          = Aops.mul (Aops.mul z u) z := by rw [h2]
        _ = Aops.mul u (Aops.mul z z) := by rw [Aops.mul_comm z u, Aops.mul_assoc]
        _ = u := by rw [hz2, Aops.mul_one]
    rw [hcalc] at hprod
    exact hprod hu
  · intro u1 u2 hu1 hu2 heq
    have h1 := mul_left_cancel Aops.toGroupOps heq
    have h2 := hOri (u2, false) hu2
    change ¬ S (Aops.inv u2, false) at h2
    rw [← h1] at h2
    exact h2 hu1
