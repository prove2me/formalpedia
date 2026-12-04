-- Prove2me | solution 1 for MinDegST.Driver.mainStmt_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T01:11:00.757112+00:00
-- url     : https://prove2.me/submissions/4d5f8b37-bdea-4f75-bad7-683ddd449b52

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram
import Theorems.hex_a4.hex_f5.Thm_MinDegST_Driver_binary_search_spec
import Theorems.hex_87.hex_e4.Thm_MinDegST_Driver_setup_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
/-! Pure facts: connectivity of edge lists, the union-find state, degrees. -/

set_option autoImplicit false

namespace MinDegST.Driver

open Function

/-! ## Union-find -/

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma lay (q : Par) : q.B + 2 * q.m + 102 = q.HA ∧ q.HA + q.n * q.n = q.PA ∧ q.PA + q.n = q.SZ ∧
    q.SZ + q.n = q.DG ∧ q.DG + q.n = q.FC ∧ q.FC + 2 * q.n = q.BS ∧ q.BS + 2 * q.n + 8 = q.BL := by
  unfold Par.BL Par.BS Par.FC Par.DG Par.SZ Par.PA Par.HA
  omega

lemma getD_app_r (l l' : List ℕ) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem chk_mainStmt_spec {Vo n B W Z C K1 K2 c2 B1 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Vo Has)
    (mono : ∀ a b, Has a → a ≤ b → Has b) (top : Has (n - 1))
    (hW : 1 ≤ W) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h1 : σ 1 = B)
    (hI : ∀ p < 3 + 2 * E.length, 1 ≤ p → σ (B + p) = (([n, E.length] ++ pairs E).getD (p - 1) 0 : ℕ))
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0)
    (hQ : ∀ t σ' F, t ≤ mainCost (parOf n E B W Z C K1 K2 c2 B1 P1 P2) W c2 →
      Found (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Has F →
      σ' 1 = ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS : ℤ) →
      σ' (parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS = ((2 * (n - 1) : ℕ) : ℤ) →
      EMem σ' ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BS + 1) F → Q t σ') :
    Runs Vo (mainStmt W Z C K1 K2 c2 P1 P2) σ Q := by
  obtain ⟨q, hq⟩ : ∃ q, q = parOf n E B W Z C K1 K2 c2 B1 P1 P2 := ⟨_, rfl⟩
  rw [← hq] at H hQ
  have qn : q.n = n := by rw [hq]; rfl
  have qE : q.E = E := by rw [hq]; rfl
  have qm : q.m = E.length := by rw [Par.m, qE]
  have qB : q.B = B := by rw [hq]; rfl
  have L := lay q
  rw [qn, qm, qB] at L
  have hn2 := H.n2
  rw [qn] at hn2
  have hBge := H.Bge
  rw [qm, qB] at hBge
  have hbig := H.big
  have hVin := H.Vin
  rw [qm, qn] at hVin
  have hBV : q.BL + q.V + 2 ≤ Vo := by
    have : 1 * (q.V + 1) ≤ (q.Jmax + 2) * (q.V + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold mainStmt parse
  refine r_seq ?_
  refine r_seq (r_const (show (1:ℤ).natAbs ≤ Vo by simp; omega) ?_)
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne]; exact h1)
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  have c1 : σ (B + 1) = (n : ℤ) := by
    rw [hI 1 (by omega) le_rfl]; rfl
  have c2' : σ (B + 2) = (E.length : ℤ) := by
    rw [hI 2 (by omega) (by omega)]; rfl
  refine r_seq (r_loadN (B + 1) (n : ℤ) (by simp) (by
    simp (disch := omega) only [update_of_ne]; exact c1) ?_)
  refine r_seq (r_addN (B + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  have eB2 : B + 1 + 1 = B + 2 := rfl
  rw [eB2]
  refine r_seq (r_loadN (B + 2) (E.length : ℤ) (by simp) (by
    simp (disch := omega) only [update_of_ne]; exact c2') ?_)
  refine r_seq (r_addN (B + 2) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; rfl) (by omega) ?_)
  have eB3 : B + 2 + 1 = B + 3 := rfl
  rw [eB3]
  refine r_addN E.length E.length (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_
  have e2m : E.length + E.length = 2 * E.length := by omega
  rw [e2m]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update (update (update (update σ 3
      (1 : ℤ)) 5 (0 : ℤ)) 33 ((B + 1 : ℕ) : ℤ)) 2 (n : ℤ)) 33 ((B + 2 : ℕ) : ℤ)) 4
      (E.length : ℤ)) 18 ((B + 3 : ℕ) : ℤ)) 19 ((2 * E.length : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 18 → a ≠ 19 → a ≠ 33 → τ a = σ a := by
    intro a _ _ _ _ _ _ _
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t2 : τ 2 = n := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
  have t4 : τ 4 = E.length := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t5 : τ 5 = ((0 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
  have t18 : τ 18 = ((B + 3 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t19 : τ 19 = ((2 * E.length : ℕ) : ℤ) := by rw [hτ, update_self]
  clear hτ
  have hE : EMem τ (B + 3) E := by
    intro j hj
    rw [g _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      show B + 3 + j = B + (3 + j) by omega, hI (3 + j) (by omega) (by omega),
      show 3 + j - 1 = [n, E.length].length + j by simp only [List.length_cons, List.length_nil]; omega,
      getD_app_r _ _ _ (by omega), Nat.add_sub_cancel_left]
  refine r_ifle (fun c => ?_) (fun _ => ?_)
  · rw [t2, t3] at c
    have : n ≤ 1 := by exact_mod_cast c
    omega
  have g1 : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 18 → a ≠ 19 → a ≠ 33 → τ a = σ a := g
  rw [hq] at H
  refine r_seq (setup_spec (B := B) (E := E) (n := n) (Has := Has) H hW hK1 hK2
    ((g 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1)
    ((g 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h0)
    t2 t3 t4 t5 t18 t19 hE
    (fun a ha => (g a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (hz a ha))
    (fun t1 σ1 ht1 hst h23 hz1 => ?_))
  rw [← hq] at H hst h23 hz1
  have eP1 : P1 = q.P1 := by rw [hq]; rfl
  have eP2 : P2 = q.P2 := by rw [hq]; rfl
  rw [eP1, eP2]
  refine binary_search_spec H mono (by rw [qn]; exact top) hst h23 hz1
    (fun t2' σ2 F ht2 hF e1 eBS hm => ?_)
  rw [qn] at eBS
  refine hQ _ _ F ?_ hF e1 eBS hm
  unfold mainCost
  rw [qn, qm]
  omega

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_mainStmt_spec := @MinDegST.Driver.chk_mainStmt_spec
