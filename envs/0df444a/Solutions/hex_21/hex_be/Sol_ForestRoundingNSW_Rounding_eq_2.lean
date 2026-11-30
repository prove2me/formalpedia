-- Prove2me | solution 1 for ForestRoundingNSW.Rounding.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T09:17:54.310122+00:00
-- url     : https://prove2.me/submissions/a1e26084-b746-47bb-8b77-0d4b1bf202e2

import Mathlib
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_dc.hex_e9.Def_ForestRoundingNSW_Rounding_SetFunctions

open ForestRoundingNSW.Rounding NonmonotoneSubmod.Shared

noncomputable def QQ {X : Type} [Fintype X] [DecidableEq X] (y : X → ℝ) (j : X) (S : Finset X) : ℝ :=
  ∏ h ∈ Finset.univ.erase j, (if h ∈ S then y h else 1 - y h)

lemma Fsplit {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (y : X → ℝ) (j : X) :
    F f y = ∑ S ∈ (Finset.univ.erase j).powerset,
      ((1 - y j) * f S + y j * f (insert j S)) * QQ y j S := by
  unfold F
  have hU : (Finset.univ : Finset (Finset X)) = (insert j (Finset.univ.erase j)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
  rw [hU, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp hS h)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp : ∏ i ∈ Finset.univ.erase j, (if i ∈ insert j S then y i else 1 - y i) = QQ y j S := by
    unfold QQ
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [Finset.mem_insert, hij]
  rw [hp, if_neg hjS, if_pos (Finset.mem_insert_self j S)]
  unfold QQ; ring

lemma QQ_congr {X : Type} [Fintype X] [DecidableEq X] (y y' : X → ℝ) (j : X)
    (h : ∀ i, i ≠ j → y i = y' i) (S : Finset X) : QQ y j S = QQ y' j S := by
  unfold QQ
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [h i (Finset.ne_of_mem_erase hi)]

theorem solution {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ)
    (hz : InUnitCube z) :
    (∀ j : X, ∃ a c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, F f (Function.update z j t) = a + c * t) ∧
    ∀ j : X, partialDeriv (F f) j z =
      sampleExp z (Finset.univ.erase j) (fun S => f (insert j S) - f S) := by
  constructor
  · intro j
    refine ⟨∑ S ∈ (Finset.univ.erase j).powerset, f S * QQ z j S,
      ∑ S ∈ (Finset.univ.erase j).powerset, (f (insert j S) - f S) * QQ z j S, fun t _ => ?_⟩
    rw [Fsplit f _ j, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [QQ_congr (Function.update z j t) z j (fun i hi => Function.update_of_ne hi _ _) S,
      Function.update_self]
    ring
  · intro j
    set A := ∑ S ∈ (Finset.univ.erase j).powerset, ((1 - z j) * f S + z j * f (insert j S)) * QQ z j S
    set Cc := ∑ S ∈ (Finset.univ.erase j).powerset, (f (insert j S) - f S) * QQ z j S
    have hfun : (fun t : ℝ => F f (z + t • Pi.single j (1 : ℝ))) = fun t => A + Cc * t := by
      funext t
      rw [Fsplit f _ j]
      simp only [A, Cc]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      have hq : QQ (z + t • Pi.single j 1) j S = QQ z j S :=
        QQ_congr _ _ j (fun i hi => by simp [Pi.single_apply, hi]) S
      rw [hq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    unfold partialDeriv
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => A + Cc * t) Cc 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul Cc).const_add A
    rw [hd.deriv]
    unfold sampleExp
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp hS
    unfold QQ
    rw [Finset.prod_ite]
    have h1 : (Finset.univ.erase j).filter (fun h => h ∈ S) = S := by
      ext h; simp only [Finset.mem_filter]; constructor
      · exact fun h' => h'.2
      · exact fun h' => ⟨hSU h', h'⟩
    have h2 : (Finset.univ.erase j).filter (fun h => ¬ h ∈ S) = Finset.univ.erase j \ S := by
      ext h; simp [Finset.mem_sdiff]
    rw [h1, h2]; ring
