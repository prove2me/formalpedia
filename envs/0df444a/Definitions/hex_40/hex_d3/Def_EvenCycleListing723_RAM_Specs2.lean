-- Prove2me | Definitions.hex_40.hex_d3.Def_EvenCycleListing723_RAM_Specs2
-- name    : EvenCycleListing723_RAM_Specs2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:33:36.491363+00:00
-- url     : https://prove2.me/theorems/40d36b39-282c-5890-990f-caaa596d50c8
-- title:
--   Specifications of the composite procedures
-- statement:
--   Specifications of one coloring round and of processing one root, and transport of invariants along memory frames.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_6d.hex_a4.Def_EvenCycleListing723_RAM_MathSpec
import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false

/-!
# Specifications of the composite procedures, and transport of invariants along `Same`
-/

namespace ECL
open Light EvenCycleListing723.Main M

/-! ## Transport -/

section transport
variable {n : ℕ} {rs : List ℕ} {m m' : ℕ → ℤ}

theorem Same.ar (h : Same n rs m m') {r : ℕ} (hr : r < 20) (hn : r ∉ rs) (i : ℕ) : ar n m' r i = ar n m r i :=
  h.2 r hr hn i

theorem InputOK.of_same {G : SimpleGraph (Fin n)} (hI : InputOK G m) (h : Same n rs m m') : InputOK G m' := by
  classical
  intro v w
  have hv := v.isLt; have hw := w.isLt
  have : 1 + v.val * n + w.val < 1 + n * n := by nlinarith
  rw [h.1 _ this]; exact hI v w

theorem AdjOK.of_same {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} (hA : AdjOK G m A) (h : Same n rs m m')
    (h0 : 0 ∉ rs) (h1 : 1 ∉ rs) (h2 : 2 ∉ rs) (h3 : 3 ∉ rs) : AdjOK G m' A := by
  have e : ∀ r i, r ∈ ({0, 1, 2, 3} : Finset ℕ) → ar n m' r i = ar n m r i := by
    intro r i hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.ar (by norm_num) h0 i
    · exact h.ar (by norm_num) h1 i
    · exact h.ar (by norm_num) h2 i
    · exact h.ar (by norm_num) h3 i
  have hl : ∀ v, adjList n m' v = adjList n m v := by
    intro v; simp only [adjList, e 2 v (by simp), e 0 _ (by simp)]
  intro v
  obtain ⟨ha, hb⟩ := hA v
  refine ⟨by rw [e 3 _ (by simp)]; exact ha, fun hv => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb hv
  refine ⟨by rw [e 2 _ (by simp)]; exact b1, by rw [hl]; exact b2, fun w => by rw [hl]; exact b3 w,
    fun x hx => b4 x (by rw [← hl]; exact hx), fun w hw => ?_⟩
  obtain ⟨c1, c2, c3⟩ := b5 w hw
  rw [e 1 _ (by simp), e 2 _ (by simp), e 0 _ (by simp)]
  exact ⟨c1, c2, c3⟩

theorem BfsOK.of_same {G : SimpleGraph (Fin n)} {kk : ℕ} {A : Finset (Fin n)} {u : Fin n}
    (hB : BfsOK G m kk A u) (h : Same n rs m m') (h4 : 4 ∉ rs) : BfsOK G m' kk A u := by
  intro y
  rw [h.ar (by norm_num) h4]
  exact hB y

theorem FamOK.of_same {NF : ℕ} {F : ℕ → ℕ → ℕ} (hF : FamOK n m NF F) (h : Same n rs m m') (h11 : 11 ∉ rs) :
    FamOK n m' NF F := by
  intro ci hci v hv
  rw [h.ar (by norm_num) h11]
  exact hF ci hci v hv

end transport

/-! ## Composite specifications -/

variable (c : Ctx) (G : SimpleGraph (Fin c.n))

local notation "n" => c.n
local notation "kk" => c.kk
local notation "s" => sC c.kk
local notation "L" => Lof c.n
local notation "NF" => NFof c.kk c.n

open Classical

/-- Cost of one coloring round. -/
noncomputable def oneColCost (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) : ℕ :=
  K * (n + 1) + K * (s + 1) * (n + 1 + Xr G kk A u) + K * (n + 1 + Xr G kk A u) +
    (K * (n + 1) + ∑ x ∈ Finset.univ.filter (fun x : Fin n =>
        layv G kk F ci A u x = 1 ∧ surv G kk F ci A u x), dfsCost c G F A u ci x) +
    K * (n + 1) + 100

/-- 11. oneColoring(u, ci). -/
def S_oneCol (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (O : List (List (Fin n))) : Prop :=
  SpecP c (s + 5) oneColB [u.val, ci]
    (fun m => RoundPre c G F A u m ∧ ci < NF ∧ CleanCol n m ∧ OutOK m kk O ∧
      RoomOK c O (emCol G kk F ci A u).card)
    (fun _ => oneColCost c G F A u ci)
    (fun m m' _ => Same n [6, 7, 8, 9, 12, 13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      ar n m' 12 0 = ar n m 12 0 ∧ CleanCol n m' ∧
      ∃ O' : List (List (Fin n)), OutOK m' kk (O ++ O') ∧ Multiset.ofList O' = (emCol G kk F ci A u).val)

/-- Cost of processing one root. -/
noncomputable def processCost (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) : ℕ :=
  K * (kk + 1) * (n + 1 + Xr G kk A u) + K * (n + 1) +
    ∑ ci ∈ Finset.range NF, (oneColCost c G F A u ci + 100) + 1000

/-- 8. processRoot(u). -/
def S_process (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (O : List (List (Fin n))) : Prop :=
  SpecP c (s + 6) processB [u.val]
    (fun m => InputOK G m ∧ AdjOK G m A ∧ u ∈ A ∧ Clean n m ∧ FamOK n m NF F ∧ (∀ ci v, F ci v < s) ∧
      ar n m 13 1 = NF ∧ OutOK m kk O ∧
      RoomOK c O (∑ ci ∈ Finset.range NF, (emCol G kk F ci A u).card))
    (fun _ => processCost c G F A u)
    (fun m m' _ => Same n [4, 6, 7, 8, 9, 12, 13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      Clean n m' ∧
      ∃ O' : List (List (Fin n)), OutOK m' kk (O ++ O') ∧
        Multiset.ofList O' = ∑ ci ∈ Finset.range NF, (emCol G kk F ci A u).val)

end ECL


