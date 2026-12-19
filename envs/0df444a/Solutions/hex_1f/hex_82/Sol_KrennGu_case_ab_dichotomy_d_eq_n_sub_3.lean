-- Prove2me | solution 1 for KrennGu.case_ab_dichotomy_d_eq_n_sub_3
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:32:33.650145+00:00
-- url     : https://prove2.me/submissions/9ce9c155-9670-4ca2-b533-be1186c6d0de

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Theorems.hex_16.hex_c0.Thm_KrennGu_universal_color_locking

open scoped BigOperators
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KrennGu

section PmSumPerm

variable {α : Type*} [CommRing α] {N D : ℕ} (W : WeightsN N D α) (ι : Fin N → Fin D)

/-- `pmSumListAux` depends only on `L` when `n = L.length`. -/
lemma pmSumList_nil : pmSumList W ι [] = 1 := rfl

lemma pmSumList_cons_cons (v : Fin N) (vs : List (Fin N)) (h : vs ≠ []) :
    pmSumList W ι (v :: vs) =
      (vs.map (fun u => W (mkEdge v u (ι v) (ι u)) * pmSumList W ι (vs.erase u))).sum := by
  cases vs with
  | nil => exact absurd rfl h
  | cons w ws =>
    dsimp [pmSumList, pmSumListAux]
    congr 1
    apply List.map_congr_left
    intro u hu
    congr 1
    have hlen : (List.erase (w :: ws) u).length = ws.length := by
      rw [List.length_erase_of_mem hu]; simp
    rw [← hlen]

/-- Helper: if `L₁ ~ L₂` are `Nodup` lists, `pmSumList W ι L₁ = pmSumList W ι L₂`. -/
lemma pmSumList_perm : ∀ (n : ℕ) (L₁ L₂ : List (Fin N)),
    L₁.length = n → L₁.Nodup → L₁.Perm L₂ → pmSumList W ι L₁ = pmSumList W ι L₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L₁ L₂ hlen hnd hperm
    have hlen₂ : L₂.length = n := hperm.length_eq.symm.trans hlen
    have hnd₂ : L₂.Nodup := hperm.nodup_iff.mp hnd
    match L₁, L₂ with
    | [], [] => rfl
    | [], _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _, [] => exact absurd hperm.length_eq (by simp)
    | [a], [b] => rfl
    | [a], _ :: _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _ :: _, [b] => exact absurd hperm.length_eq (by simp)
    | a :: b :: L₁', c :: d :: L₂' =>
      -- Use List.Perm.induction_on? Easier: handle two cases: a = c, or a ∈ d :: L₂'!
      by_cases hac : a = c
      · subst hac
        have hperm_tail : (b :: L₁').Perm (d :: L₂') := hperm.cons_inv
        have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
        rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι a (d :: L₂') (List.cons_ne_nil _ _)]
        have hmap_perm : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))).Perm
            ((d :: L₂').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
            apply List.map_congr_left
            intro u hu
            congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]
          exact hperm_tail.map _
        exact hmap_perm.sum_eq
      · -- a ≠ c: first reduce L₂ = c :: d :: L₂' to c :: a :: L₃, and L₁ = a :: b :: L₁' to a :: c :: L₃!
        have ha_in : a ∈ d :: L₂' := by
          have := hperm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with rfl | h
          · exact absurd rfl hac
          · exact h
        have hc_in : c ∈ b :: L₁' := by
          have := hperm.symm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm hac
          · exact h
        let L₃ := (b :: L₁').erase c
        have hperm_1 : (a :: b :: L₁').Perm (a :: c :: L₃) :=
          (List.perm_cons_erase hc_in).cons a
        have hperm_2 : (c :: d :: L₂').Perm (c :: a :: L₃) := by
          have h1 : (a :: c :: L₃).Perm (c :: a :: L₃) := List.Perm.swap c a L₃
          exact (hperm.symm.trans hperm_1).trans h1
        -- Reduce both sides to (a :: c :: L₃) and (c :: a :: L₃) using the same-head case!
        have hsame1 : pmSumList W ι (a :: b :: L₁') = pmSumList W ι (a :: c :: L₃) := by
          have hperm_tail : (b :: L₁').Perm (c :: L₃) := hperm_1.cons_inv
          have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
          rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((c :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        have hsame2 : pmSumList W ι (c :: d :: L₂') = pmSumList W ι (c :: a :: L₃) := by
          have hperm_tail : (d :: L₂').Perm (a :: L₃) := hperm_2.cons_inv
          have hnd_tail : (d :: L₂').Nodup := (List.nodup_cons.mp hnd₂).2
          rw [pmSumList_cons_cons W ι c (d :: L₂') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) =
              ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((a :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((d :: L₂').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen₂ ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        rw [hsame1, hsame2]
        -- Now prove the adjacent swap: pmSumList W ι (a :: c :: L₃) = pmSumList W ι (c :: a :: L₃)!
        have hnd_ac : (a :: c :: L₃).Nodup := hperm_1.nodup_iff.mp hnd
        have ha_not_L₃ : a ∉ L₃ := fun h => (List.nodup_cons.mp hnd_ac).1 (List.mem_cons_of_mem c h)
        have hc_not_L₃ : c ∉ L₃ := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).1
        have hnd_L₃ : L₃.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).2
        have hlen_L₃ : L₃.length + 2 = n := by
          have := hperm_1.length_eq.symm.trans hlen; simpa using this
        rw [pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
        rw [mkEdge_symm a c (ι a) (ι c) hac]
        congr 1
        -- Remaining sums over u ∈ L₃:
        -- LHS: ∑ u ∈ L₃, W(a, u) * pmSumList (c :: L₃.erase u)
        -- RHS: ∑ u ∈ L₃, W(c, u) * pmSumList (a :: L₃.erase u)
        cases hL₃_eq : L₃ with
        | nil => simp
        | cons x xs =>
          -- Expand both sides as double sums over (u, v) ∈ L₃ with u ≠ v!
          have hexp : ∀ (p q : Fin N), p ≠ q → p ∉ L₃ → q ∉ L₃ →
              (L₃.map (fun u => W (mkEdge p u (ι p) (ι u)) * pmSumList W ι ((q :: L₃).erase u))).sum =
              (L₃.map (fun u => (L₃.map (fun v =>
                if v = u then 0 else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum)).sum := by
            intro p q hpq hpL hqL
            congr 1
            apply List.map_congr_left; intro u hu
            have huq : u ≠ q := fun h => hqL (h ▸ hu)
            have her : (q :: L₃).erase u = q :: L₃.erase u := by
              rw [List.erase_cons_tail (by simp [huq.symm])]
            rw [her]
            cases hLu : L₃.erase u with
            | nil =>
              -- L₃ = [u], so pmSumList [q] = 0 and RHS inner sum is 0!
              have hpm0 : pmSumList W ι [q] = 0 := rfl
              rw [hpm0, mul_zero]
              symm; apply List.sum_eq_zero; intro y hy
              rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
              have hvu : v = u := by
                by_contra hne
                have : v ∈ L₃.erase u := (List.mem_erase_of_ne hne).mpr hv
                rw [hLu] at this; exact List.not_mem_nil this
              simp [hvu]
            | cons y ys =>
              rw [pmSumList_cons_cons W ι q (y :: ys) (List.cons_ne_nil _ _), ← hLu]
              -- Turn W(p,u) * ∑_{v ∈ L₃.erase u} W(q,v) * pmSumList ((L₃.erase u).erase v)
              -- into ∑_{v ∈ L₃} if v = u then 0 else ...
              have hmul_sum : ∀ (c0 : α) (M : List α), c0 * M.sum = (M.map (c0 * ·)).sum := by
                intro c0 M; induction M with | nil => simp | cons z zs ihM => simp [mul_add, ihM]
              rw [hmul_sum, List.map_map]
              have hperm_u : L₃.Perm (u :: L₃.erase u) := List.perm_cons_erase hu
              have hsum_eq := (hperm_u.map (fun v =>
                if v = u then (0 : α) else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum_eq
              rw [hsum_eq, List.map_cons, if_pos rfl, List.sum_cons, zero_add]
              congr 1
              apply List.map_congr_left; intro v hv
              have hvu : v ≠ u := fun h => by
                have hnd_u : (u :: L₃.erase u).Nodup := hperm_u.nodup_iff.mp hnd_L₃
                exact (List.nodup_cons.mp hnd_u).1 (h ▸ hv)
              rw [if_neg hvu]; dsimp [Function.comp_apply]; ring
          rw [← hL₃_eq]
          rw [hexp a c hac ha_not_L₃ hc_not_L₃, hexp c a (Ne.symm hac) hc_not_L₃ ha_not_L₃]
          -- Swap double List.sum over L₃!
          have hswap : ∀ (M : List (Fin N)) (f : Fin N → Fin N → α),
              (M.map (fun u => (M.map (fun v => f u v)).sum)).sum =
              (M.map (fun v => (M.map (fun u => f u v)).sum)).sum := by
            intro M f
            have hadd : ∀ (A B : List α), A.length = B.length →
                (List.zipWith (· + ·) A B).sum = A.sum + B.sum := by
              intro A B; induction A generalizing B with
              | nil => intro h; cases B <;> simp_all
              | cons x xs ihA =>
                intro h; cases B with
                | nil => simp at h
                | cons y ys => simp [ihA ys (by simpa using h)]; ring
            have hgen : ∀ (M1 M2 : List (Fin N)),
                (M1.map (fun u => (M2.map (fun v => f u v)).sum)).sum =
                (M2.map (fun v => (M1.map (fun u => f u v)).sum)).sum := by
              intro M1 M2
              induction M1 with
              | nil =>
                simp only [List.map_nil, List.sum_nil]
                symm; apply List.sum_eq_zero; intro x hx
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
              | cons u us ih1 =>
                simp only [List.map_cons, List.sum_cons, ih1]
                have hzip : M2.map (fun v => f u v + (us.map (fun u' => f u' v)).sum) =
                    List.zipWith (· + ·) (M2.map (fun v => f u v))
                      (M2.map (fun v => (us.map (fun u' => f u' v)).sum)) := by
                  induction M2 with | nil => rfl | cons v vs ih2 => simp [ih2]
                rw [hzip, hadd _ _ (by simp)]
            exact hgen M M
          rw [hswap L₃]
          congr 1; apply List.map_congr_left; intro v hv
          congr 1; apply List.map_congr_left; intro u hu
          by_cases hvu : v = u
          · subst hvu; simp
          · rw [if_neg hvu, if_neg (Ne.symm hvu)]
            have hperm_er : ((L₃.erase u).erase v).Perm ((L₃.erase v).erase u) := by
              have h1 : (u :: v :: (L₃.erase u).erase v).Perm L₃ := by
                have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
                exact ((List.perm_cons_erase hv_in).symm.cons u).trans (List.perm_cons_erase hu).symm
              have h2 : (v :: u :: (L₃.erase v).erase u).Perm L₃ := by
                have hu_in : u ∈ L₃.erase v := (List.mem_erase_of_ne (Ne.symm hvu)).mpr hu
                exact ((List.perm_cons_erase hu_in).symm.cons v).trans (List.perm_cons_erase hv).symm
              have h3 : (u :: v :: (L₃.erase u).erase v).Perm (u :: v :: (L₃.erase v).erase u) :=
                (h1.trans h2.symm).trans (List.Perm.swap u v _)
              exact h3.cons_inv.cons_inv
            have hlt : ((L₃.erase u).erase v).length < n := by
              have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
              rw [List.length_erase_of_mem hv_in, List.length_erase_of_mem hu]; omega
            rw [ih _ hlt _ _ rfl ((hnd_L₃.erase u).erase v) hperm_er]
            ring

end PmSumPerm

end KrennGu

open KrennGu in
theorem solution {F : Type*} [Field F] [Infinite F] {N : ℕ} (hN : 6 ≤ N)
    (W : WeightsN N (N - 3) F) (hW : EqSystemN N (N - 3) W) :
    ∀ u : Fin N, ∃ (v_of : Fin (N - 3) ↪ {v : Fin N // v ≠ u})
      (w₁ w₂ : Fin N) (_hw₁ : w₁ ≠ u) (_hw₂ : w₂ ≠ u) (_hw12 : w₁ ≠ w₂)
      (_hd1 : ∀ c, (v_of c).1 ≠ w₁) (_hd2 : ∀ c, (v_of c).1 ≠ w₂),
      (∀ c : Fin (N - 3), (∀ j a : Fin (N - 3), a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin (N - 3), W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (
        -- Case A0: one unlocked edge vanishes identically
        ((∀ j k : Fin (N - 3), W (mkEdge u w₁ j k) = 0) ∨
         (∀ j k : Fin (N - 3), W (mkEdge u w₂ j k) = 0))
        ∨
        -- Case A1: both unlocked edges are rank-1 with shared column vector μ, forcing pure locked edges!
        (∃ μ a₁ a₂ : Fin (N - 3) → F,
          (∀ j k : Fin (N - 3), W (mkEdge u w₁ j k) = μ j * a₁ k) ∧
          (∀ j k : Fin (N - 3), W (mkEdge u w₂ j k) = -(μ j * a₂ k)) ∧
          (∀ c : Fin (N - 3),
            (¬ (a₁ c ≠ 0 ∧ ∀ a, a ≠ c → a₁ a = 0)) →
            (¬ (a₂ c ≠ 0 ∧ ∀ a, a ≠ c → a₂ a = 0)) →
            (∀ j a : Fin (N - 3), (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
            W (mkEdge u (v_of c).1 c c) ≠ 0))
        ∨
        -- Case B: double derangement annihilation on V \ {u, w₁} and V \ {u, w₂}
        (∀ (ι : Fin N → Fin (N - 3)), (∀ s : Fin (N - 3), ι (v_of s).1 ≠ s) →
          pmSumList W ι (((List.finRange N).erase u).erase w₁) = 0 ∧
          pmSumList W ι (((List.finRange N).erase u).erase w₂) = 0)
      ) := by
  classical
  let D := N - 3
  have hD : 3 ≤ D := by omega
  intro u
  obtain ⟨v_of, hv_lock⟩ := universal_color_locking (by omega : 4 ≤ N) hD W hW u
  -- Find the two distinct unlocked neighbors w₁ ≠ w₂ ∈ Fin N \ ({u} ∪ range v_of)!
  let lockedSet : Finset (Fin N) := Finset.univ.image (fun c : Fin D => (v_of c).1)
  have hcard_locked : lockedSet.card = D := by
    rw [Finset.card_image_of_injective _ (fun c1 c2 h => v_of.injective (Subtype.ext h)), Finset.card_fin]
  have hu_not_locked : u ∉ lockedSet := fun hmem => by
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩; exact (v_of c).2 hc
  let usedSet : Finset (Fin N) := insert u lockedSet
  have hcard_used : usedSet.card = N - 2 := by
    rw [Finset.card_insert_of_notMem hu_not_locked, hcard_locked]; omega
  let remSet : Finset (Fin N) := Finset.univ \ usedSet
  have hcard_rem : remSet.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_used]; omega
  obtain ⟨w₁, w₂, hw12, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
  have hw1_mem : w₁ ∈ remSet := by rw [hrem_eq]; simp
  have hw2_mem : w₂ ∈ remSet := by rw [hrem_eq]; simp
  have hw1_not : w₁ ∉ usedSet := (Finset.mem_sdiff.mp hw1_mem).2
  have hw2_not : w₂ ∉ usedSet := (Finset.mem_sdiff.mp hw2_mem).2
  have hw₁ : w₁ ≠ u := fun h => hw1_not (h ▸ Finset.mem_insert_self u lockedSet)
  have hw₂ : w₂ ≠ u := fun h => hw2_not (h ▸ Finset.mem_insert_self u lockedSet)
  have hd1 : ∀ c : Fin D, (v_of c).1 ≠ w₁ := fun c h =>
    hw1_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, h⟩))
  have hd2 : ∀ c : Fin D, (v_of c).1 ≠ w₂ := fun c h =>
    hw2_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, h⟩))
  -- Build permutation of List.finRange N as u :: w₁ :: w₂ :: L_locked
  let L_locked : List (Fin N) := (List.finRange D).map (fun c => (v_of c).1)
  have hnd_L : L_locked.Nodup := (List.nodup_finRange D).map (fun c1 c2 h => v_of.injective (Subtype.ext h))
  have hL_perm : (List.finRange N).Perm (u :: w₁ :: w₂ :: L_locked) := by
    have hnd1 : (List.finRange N).Nodup := List.nodup_finRange N
    have hnd2 : (u :: w₁ :: w₂ :: L_locked).Nodup := by
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, hnd_L⟩
      · intro h; rcases List.mem_cons.mp h with rfl | h1
        · exact hw₁.symm rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hw₂.symm rfl
          · rcases List.mem_map.mp h2 with ⟨c, _, hc⟩; exact (v_of c).2 hc
      · intro h; rcases List.mem_cons.mp h with rfl | h1
        · exact hw12 rfl
        · rcases List.mem_map.mp h1 with ⟨c, _, hc⟩; exact hd1 c hc
      · intro h; rcases List.mem_map.mp h with ⟨c, _, hc⟩; exact hd2 c hc
    have hlen : (u :: w₁ :: w₂ :: L_locked).length = N := by simp [L_locked]; omega
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [List.mem_finRange, true_iff]
    by_contra hx
    have hsub : (u :: w₁ :: w₂ :: L_locked).toFinset ⊆ Finset.univ.erase x := by
      intro y hy; rw [Finset.mem_erase]
      exact ⟨fun hyx => hx (hyx ▸ List.mem_toFinset.mp hy), Finset.mem_univ y⟩
    have hcard_l : (u :: w₁ :: w₂ :: L_locked).toFinset.card = N := by
      rw [List.toFinset_card_of_nodup hnd2, hlen]
    have hle := Finset.card_le_card hsub
    rw [hcard_l, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hle
    omega
  -- Permutations for ((List.finRange N).erase u).erase w₁ ~ w₂ :: L_locked and ... w₂ ~ w₁ :: L_locked
  have hperm_er1 : (((List.finRange N).erase u).erase w₁).Perm (w₂ :: L_locked) := by
    have h1 : (List.finRange N).Perm (u :: (List.finRange N).erase u) :=
      List.perm_cons_erase (List.mem_finRange u)
    have h2 : ((List.finRange N).erase u).Perm (w₁ :: w₂ :: L_locked) :=
      (h1.symm.trans hL_perm).cons_inv
    have hw1_in : w₁ ∈ (List.finRange N).erase u :=
      (List.mem_erase_of_ne hw₁).mpr (List.mem_finRange w₁)
    have h3 : ((List.finRange N).erase u).Perm (w₁ :: ((List.finRange N).erase u).erase w₁) :=
      List.perm_cons_erase hw1_in
    exact (h3.symm.trans h2).cons_inv
  have hperm_er2 : (((List.finRange N).erase u).erase w₂).Perm (w₁ :: L_locked) := by
    have h1 : (List.finRange N).Perm (u :: (List.finRange N).erase u) :=
      List.perm_cons_erase (List.mem_finRange u)
    have h2 : ((List.finRange N).erase u).Perm (w₂ :: w₁ :: L_locked) :=
      ((h1.symm.trans hL_perm).cons_inv).trans (List.Perm.swap w₂ w₁ L_locked)
    have hw2_in : w₂ ∈ (List.finRange N).erase u :=
      (List.mem_erase_of_ne hw₂).mpr (List.mem_finRange w₂)
    have h3 : ((List.finRange N).erase u).Perm (w₂ :: ((List.finRange N).erase u).erase w₂) :=
      List.perm_cons_erase hw2_in
    exact (h3.symm.trans h2).cons_inv
  -- Helper: pmSumList depends only on ι restricted to L
  have hpm_congr : ∀ (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
      (∀ x ∈ L, ι₁ x = ι₂ x) → pmSumList W ι₁ L = pmSumList W ι₂ L := by
    intro L
    have haux : ∀ (k : ℕ) (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
        L.length = k → (∀ x ∈ L, ι₁ x = ι₂ x) → pmSumListAux W ι₁ k L = pmSumListAux W ι₂ k L := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro L ι₁ ι₂ hlen hcong
        match k, L with
        | 0, _ => rfl
        | 1, _ => rfl
        | _ + 2, [] => rfl
        | _ + 2, [_] => rfl
        | k' + 2, v :: vs =>
          cases vs with
          | nil => rfl
          | cons y ys =>
            simp only [pmSumListAux]
            congr 1; apply List.map_congr_left; intro z hz
            rw [hcong v List.mem_cons_self, hcong z (List.mem_cons_of_mem v hz)]
            congr 1
            exact ihk k' (by omega) ((y :: ys).erase z) ι₁ ι₂
              (by rw [List.length_erase_of_mem hz]; simp only [List.length_cons] at hlen ⊢; omega)
              (fun q hq => hcong q (List.mem_cons_of_mem v (List.mem_of_mem_erase hq)))
    exact fun ι₁ ι₂ h => haux L.length L ι₁ ι₂ rfl h
  -- Helper: build vertex coloring from (cu, cw1, cw2, f)
  let mkCol (cu cw1 cw2 : Fin D) (f : Fin D → Fin D) : Fin N → Fin D := fun x =>
    if x = u then cu
    else if x = w₁ then cw1
    else if x = w₂ then cw2
    else if h : ∃ c : Fin D, (v_of c).1 = x then f (Classical.choose h)
    else cu
  have hmk_u : ∀ cu cw1 cw2 f, mkCol cu cw1 cw2 f u = cu := fun _ _ _ _ => by simp [mkCol]
  have hmk_w1 : ∀ cu cw1 cw2 f, mkCol cu cw1 cw2 f w₁ = cw1 := fun _ _ _ _ => by simp [mkCol, hw₁]
  have hmk_w2 : ∀ cu cw1 cw2 f, mkCol cu cw1 cw2 f w₂ = cw2 := fun _ _ _ _ => by simp [mkCol, hw₂, hw12.symm]
  have hmk_v : ∀ cu cw1 cw2 f c, mkCol cu cw1 cw2 f (v_of c).1 = f c := by
    intro cu cw1 cw2 f c
    dsimp [mkCol]
    rw [if_neg (v_of c).2, if_neg (hd1 c), if_neg (hd2 c)]
    have hex : ∃ c' : Fin D, (v_of c').1 = (v_of c).1 := ⟨c, rfl⟩
    rw [dif_pos hex]
    congr 1; exact v_of.injective (Subtype.ext (Classical.choose_spec hex))
  -- Assemble the outer existential and prove Case A0 ∨ Case A1 ∨ Case B!
  refine ⟨v_of, w₁, w₂, hw₁, hw₂, hw12, hd1, hd2, hv_lock, ?_⟩
  by_cases hB : ∀ (ι : Fin N → Fin D), (∀ s : Fin D, ι (v_of s).1 ≠ s) →
      pmSumList W ι (((List.finRange N).erase u).erase w₁) = 0 ∧
      pmSumList W ι (((List.finRange N).erase u).erase w₂) = 0
  · exact Or.inr (Or.inr hB)
  · -- Case B fails! Extract ι0 with ∀ s, ι0 (v_of s) ≠ s and either pm(er1) ≠ 0 or pm(er2) ≠ 0!
    push Not at hB
    rcases hB with ⟨ι0, hι0_der, hι0_nz⟩
    let f0 : Fin D → Fin D := fun s => ι0 (v_of s).1
    have hf0_der : ∀ s : Fin D, f0 s ≠ s := hι0_der
    let a₂ : Fin D → F := fun k2 =>
      pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 f0) (w₂ :: L_locked)
    let a₁ : Fin D → F := fun k1 =>
      pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ f0) (w₁ :: L_locked)
    -- Key bilinear identity: ∀ j k1 k2, W(u, w₁, j, k1) * a₂ k2 + W(u, w₂, j, k2) * a₁ k1 = 0!
    have hbilin : ∀ j k1 k2 : Fin D, W (mkEdge u w₁ j k1) * a₂ k2 + W (mkEdge u w₂ j k2) * a₁ k1 = 0 := by
      intro j k1 k2
      have hnot_all : ¬ allEqual (mkCol j k1 k2 f0) := by
        intro hall
        have h1 := hall u (v_of j).1
        rw [hmk_u, hmk_v] at h1
        exact hf0_der j h1.symm
      have h0 : pmSumN N D W (mkCol j k1 k2 f0) = 0 := by rw [hW (mkCol j k1 k2 f0), if_neg hnot_all]
      dsimp [pmSumN] at h0
      rw [pmSumList_perm W (mkCol j k1 k2 f0) N (List.finRange N) (u :: w₁ :: w₂ :: L_locked)
            List.length_finRange (List.nodup_finRange N) hL_perm] at h0
      rw [pmSumList_cons_cons W (mkCol j k1 k2 f0) u (w₁ :: w₂ :: L_locked) (List.cons_ne_nil _ _)] at h0
      simp only [List.map_cons, List.sum_cons, List.erase_cons_head, hmk_u, hmk_w1, hmk_w2] at h0
      have her2 : (w₁ :: w₂ :: L_locked).erase w₂ = w₁ :: L_locked := by
        rw [List.erase_cons_tail (by rw [beq_iff_eq]; exact hw12), List.erase_cons_head]
      rw [her2] at h0
      have hrest0 : (L_locked.map (fun x => W (mkEdge u x j (mkCol j k1 k2 f0 x)) *
          pmSumList W (mkCol j k1 k2 f0) ((w₁ :: w₂ :: L_locked).erase x))).sum = 0 := by
        apply List.sum_eq_zero; intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        rw [hmk_v, (hv_lock s).1 j (f0 s) (hf0_der s), zero_mul]
      rw [hrest0, add_zero] at h0
      have hc2 : pmSumList W (mkCol j k1 k2 f0) (w₂ :: L_locked) = a₂ k2 := by
        apply hpm_congr; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx2
        · rw [hmk_w2, hmk_w2]
        · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; rw [hmk_v, hmk_v]
      have hc1 : pmSumList W (mkCol j k1 k2 f0) (w₁ :: L_locked) = a₁ k1 := by
        apply hpm_congr; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx2
        · rw [hmk_w1, hmk_w1]
        · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; rw [hmk_v, hmk_v]
      rw [hc2, hc1] at h0
      exact h0
    -- Also show (∃ k2, a₂ k2 ≠ 0) ∨ (∃ k1, a₁ k1 ≠ 0) from hι0_nz!
    have ha_nz : (∃ k2 : Fin D, a₂ k2 ≠ 0) ∨ (∃ k1 : Fin D, a₁ k1 ≠ 0) := by
      by_cases h1 : pmSumList W ι0 (((List.finRange N).erase u).erase w₁) = 0
      · right
        have h2 : pmSumList W ι0 (((List.finRange N).erase u).erase w₂) ≠ 0 := hι0_nz h1
        refine ⟨ι0 w₁, ?_⟩
        intro ha0
        apply h2
        have hnd_er2 : (((List.finRange N).erase u).erase w₂).Nodup :=
          ((List.nodup_finRange N).erase u).erase w₂
        rw [pmSumList_perm W ι0 _ _ (w₁ :: L_locked) rfl hnd_er2 hperm_er2]
        rw [← ha0]
        apply hpm_congr; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx2
        · rw [hmk_w1]
        · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; rw [hmk_v]
      · left
        refine ⟨ι0 w₂, ?_⟩
        intro ha0
        apply h1
        have hnd_er1 : (((List.finRange N).erase u).erase w₁).Nodup :=
          ((List.nodup_finRange N).erase u).erase w₁
        rw [pmSumList_perm W ι0 _ _ (w₂ :: L_locked) rfl hnd_er1 hperm_er1]
        rw [← ha0]
        apply hpm_congr; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx2
        · rw [hmk_w2]
        · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; rw [hmk_v]
    -- Now split into Case A0 (one of a₁, a₂ is zero) vs Case A1 (both a₁, a₂ nonzero)!
    by_cases ha1_0 : ∀ k1 : Fin D, a₁ k1 = 0
    · -- a₂ must be nonzero -> W(u, w₁) = 0 -> Case A0!
      left; left
      rcases ha_nz with ⟨k2, hk2⟩ | ⟨k1, hk1⟩
      · intro j k1
        have hb := hbilin j k1 k2
        rw [ha1_0 k1, mul_zero, add_zero] at hb
        exact (mul_eq_zero.mp hb).resolve_right hk2
      · exact absurd (ha1_0 k1) hk1
    · by_cases ha2_0 : ∀ k2 : Fin D, a₂ k2 = 0
      · -- a₁ must be nonzero -> W(u, w₂) = 0 -> Case A0!
        left; right
        push Not at ha1_0
        rcases ha1_0 with ⟨k1, hk1⟩
        intro j k2
        have hb := hbilin j k1 k2
        rw [ha2_0 k2, mul_zero, zero_add] at hb
        exact (mul_eq_zero.mp hb).resolve_right hk1
      · -- BOTH a₁ and a₂ are nonzero -> Case A1!
        right; left
        push Not at ha1_0 ha2_0
        rcases ha1_0 with ⟨k1_star, hk1_star⟩
        rcases ha2_0 with ⟨k2_star, hk2_star⟩
        let μ : Fin D → F := fun j => W (mkEdge u w₁ j k1_star) / a₁ k1_star
        have hW2 : ∀ j k2 : Fin D, W (mkEdge u w₂ j k2) = -(μ j * a₂ k2) := by
          intro j k2
          have hb := hbilin j k1_star k2
          apply mul_right_cancel₀ hk1_star
          calc W (mkEdge u w₂ j k2) * a₁ k1_star
              = -(W (mkEdge u w₁ j k1_star) * a₂ k2) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hb
            _ = -(μ j * a₂ k2) * a₁ k1_star := by
                dsimp [μ]
                rw [neg_mul, mul_assoc, mul_comm (a₂ k2) (a₁ k1_star), ← mul_assoc, div_mul_cancel₀ _ hk1_star]
        have hW1 : ∀ j k1 : Fin D, W (mkEdge u w₁ j k1) = μ j * a₁ k1 := by
          intro j k1
          have hb := hbilin j k1 k2_star
          rw [hW2 j k2_star] at hb
          apply mul_right_cancel₀ hk2_star
          calc W (mkEdge u w₁ j k1) * a₂ k2_star
              = (μ j * a₂ k2_star) * a₁ k1 := by rw [← sub_eq_zero]; rw [← hb]; ring
            _ = (μ j * a₁ k1) * a₂ k2_star := by ring
        refine ⟨μ, a₁, a₂, hW1, hW2, ?_⟩
        -- Prove pure locked edge for every c where neither a₁ nor a₂ is supported solely at c!
        intro (c : Fin D) hna1 hna2
        -- Construct lam1 ∈ a₁^⊥ with lam1 c ≠ 0, and lam2 ∈ a₂^⊥ with lam2 c ≠ 0!
        have hex_orth : ∀ (a : Fin D → F), ¬ (a c ≠ 0 ∧ ∀ x, x ≠ c → a x = 0) →
            ∃ lam : Fin D → F, (∑ x : Fin D, a x * lam x = 0) ∧ lam c ≠ 0 := by
          intro a hna
          by_cases hac : a c = 0
          · refine ⟨fun x => if x = c then 1 else 0, ?_, by simp⟩
            simp [hac]
          · have hex_x : ∃ x : Fin D, x ≠ c ∧ a x ≠ 0 := by
              by_contra hno; push Not at hno; exact hna ⟨hac, hno⟩
            rcases hex_x with ⟨x0, hx0c, hax0⟩
            refine ⟨fun x => if x = c then a x0 else if x = x0 then -a c else 0, ?_, by simp [hax0]⟩
            have hterm : ∀ x : Fin D, a x * (if x = c then a x0 else if x = x0 then -a c else 0) =
                (if x = c then a c * a x0 else 0) + (if x = x0 then -(a x0 * a c) else 0) := by
              intro x
              by_cases h1 : x = c
              · subst h1; simp [hx0c.symm]
              · by_cases h2 : x = x0
                · subst h2; simp [h1, mul_comm]
                · simp [h1, h2]
            simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        obtain ⟨lam1, hlam1_orth, hlam1_nz⟩ := hex_orth a₁ hna1
        obtain ⟨lam2, hlam2_orth, hlam2_nz⟩ := hex_orth a₂ hna2
        -- Sum EqSystemN over (k1, k2) weighted by lam1 k1 * lam2 k2 at f = fun _ => c!
        let S_val : F := ∑ k1 : Fin D, ∑ k2 : Fin D,
          pmSumList W (mkCol ⟨0, by omega⟩ k1 k2 (fun _ => c)) ((w₁ :: w₂ :: L_locked).erase (v_of c).1) *
            lam1 k1 * lam2 k2
        have hsum_eq : ∀ j : Fin D, W (mkEdge u (v_of c).1 j c) * S_val =
            if j = c then lam1 c * lam2 c else 0 := by
          intro j
          -- First compute ∑ k1, ∑ k2, pmSumN W (mkCol j k1 k2 (fun _ => c)) * lam1 k1 * lam2 k2!
          have hrhs : ∑ k1 : Fin D, ∑ k2 : Fin D,
              pmSumN N D W (mkCol j k1 k2 (fun _ => c)) * lam1 k1 * lam2 k2 =
              if j = c then lam1 c * lam2 c else 0 := by
            have hall_iff : ∀ k1 k2 : Fin D, allEqual (mkCol j k1 k2 (fun _ => c)) ↔ (j = c ∧ k1 = c ∧ k2 = c) := by
              intro k1 k2; constructor
              · intro hall
                have hj : j = c := by have := hall u (v_of c).1; simp only [hmk_u, hmk_v] at this; exact this
                have hk1 : k1 = c := by have := hall w₁ (v_of c).1; simp only [hmk_w1, hmk_v] at this; exact this
                have hk2 : k2 = c := by have := hall w₂ (v_of c).1; simp only [hmk_w2, hmk_v] at this; exact this
                exact ⟨hj, hk1, hk2⟩
              · rintro ⟨hjc, hk1c, hk2c⟩ x y
                have hval : ∀ z : Fin N, mkCol j k1 k2 (fun _ => c) z = c := by
                  intro z
                  have hz : z ∈ u :: w₁ :: w₂ :: L_locked := hL_perm.subset (List.mem_finRange z)
                  rcases List.mem_cons.mp hz with rfl | hz1
                  · simp only [hmk_u, hjc]
                  · rcases List.mem_cons.mp hz1 with rfl | hz2
                    · simp only [hmk_w1, hk1c]
                    · rcases List.mem_cons.mp hz2 with rfl | hz3
                      · simp only [hmk_w2, hk2c]
                      · rcases List.mem_map.mp hz3 with ⟨s, _, rfl⟩; simp only [hmk_v]
                rw [hval x, hval y]
            have hterm : ∀ k1 k2 : Fin D,
                pmSumN N D W (mkCol j k1 k2 (fun _ => c)) * lam1 k1 * lam2 k2 =
                if k1 = c ∧ k2 = c then (if j = c then lam1 c * lam2 c else 0) else 0 := by
              intro k1 k2
              rw [hW (mkCol j k1 k2 (fun _ => c)), if_congr (hall_iff k1 k2) rfl rfl]
              by_cases h12 : k1 = c ∧ k2 = c
              · rcases h12 with ⟨hk1, hk2⟩; subst k1 k2
                by_cases hjc : j = c <;> simp [hjc]
              · simp [h12]
            simp_rw [hterm]
            have hinner : ∀ k1 : Fin D,
                (∑ k2 : Fin D, if k1 = c ∧ k2 = c then (if j = c then lam1 c * lam2 c else 0) else 0) =
                if k1 = c then (if j = c then lam1 c * lam2 c else 0) else 0 := by
              intro k1
              by_cases hk1 : k1 = c
              · subst hk1; simp
              · simp [hk1]
            simp_rw [hinner]
            simp
          rw [← hrhs]
          -- Expand pmSumN along u :: w₁ :: w₂ :: L_locked!
          have hexp : ∀ k1 k2 : Fin D,
              pmSumN N D W (mkCol j k1 k2 (fun _ => c)) =
              (μ j * a₁ k1) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) +
              (-(μ j * a₂ k2)) * pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) +
              W (mkEdge u (v_of c).1 j c) *
                pmSumList W (mkCol ⟨0, by omega⟩ k1 k2 (fun _ => c)) ((w₁ :: w₂ :: L_locked).erase (v_of c).1) := by
            intro k1 k2
            dsimp [pmSumN]
            rw [pmSumList_perm W (mkCol j k1 k2 (fun _ => c)) N (List.finRange N) (u :: w₁ :: w₂ :: L_locked)
                  List.length_finRange (List.nodup_finRange N) hL_perm]
            rw [pmSumList_cons_cons W (mkCol j k1 k2 (fun _ => c)) u (w₁ :: w₂ :: L_locked) (List.cons_ne_nil _ _)]
            simp only [List.map_cons, List.sum_cons, List.erase_cons_head, hmk_u, hmk_w1, hmk_w2]
            have her2 : (w₁ :: w₂ :: L_locked).erase w₂ = w₁ :: L_locked := by
              rw [List.erase_cons_tail (by rw [beq_iff_eq]; exact hw12), List.erase_cons_head]
            rw [her2, hW1 j k1, hW2 j k2]
            have hcon1 : pmSumList W (mkCol j k1 k2 (fun _ => c)) (w₂ :: L_locked) =
                pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) := by
              apply hpm_congr; intro x hx
              rcases List.mem_cons.mp hx with rfl | hx2
              · simp only [hmk_w2]
              · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; simp only [hmk_v]
            have hcon2 : pmSumList W (mkCol j k1 k2 (fun _ => c)) (w₁ :: L_locked) =
                pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) := by
              apply hpm_congr; intro x hx
              rcases List.mem_cons.mp hx with rfl | hx2
              · simp only [hmk_w1]
              · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; simp only [hmk_v]
            rw [hcon1, hcon2, add_assoc]
            congr 2
            dsimp [L_locked]; rw [List.map_map, (Fin.sum_univ_def _).symm]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
            simp only [Function.comp_apply]
            have hrest0 : ∑ s ∈ Finset.univ.erase c,
                W (mkEdge u (v_of s).1 j (mkCol j k1 k2 (fun _ => c) (v_of s).1)) *
                  pmSumList W (mkCol j k1 k2 (fun _ => c)) ((w₁ :: w₂ :: List.map (fun c => (v_of c).1) (List.finRange D)).erase (v_of s).1) = 0 := by
              apply Finset.sum_eq_zero; intro s hs
              simp only [hmk_v]
              rw [(hv_lock s).1 j c (Finset.ne_of_mem_erase hs).symm, zero_mul]
            rw [hrest0, add_zero]
            simp only [hmk_v]
            congr 1
            apply hpm_congr; intro x hx
            have hx_in : x ∈ w₁ :: w₂ :: L_locked := List.mem_of_mem_erase hx
            rcases List.mem_cons.mp hx_in with rfl | hx1
            · simp only [hmk_w1]
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · simp only [hmk_w2]
              · rcases List.mem_map.mp hx2 with ⟨s, _, rfl⟩; simp only [hmk_v]
          simp_rw [hexp]
          have hsum_split :
              (∑ k1 : Fin D, ∑ k2 : Fin D,
                ((μ j * a₁ k1) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) +
                 -(μ j * a₂ k2) * pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) +
                 W (mkEdge u (v_of c).1 j c) *
                   pmSumList W (mkCol ⟨0, by omega⟩ k1 k2 (fun _ => c)) ((w₁ :: w₂ :: L_locked).erase (v_of c).1)) *
                lam1 k1 * lam2 k2) =
              (∑ k2 : Fin D, (∑ k1 : Fin D, a₁ k1 * lam1 k1) *
                (μ j * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) * lam2 k2)) +
              (∑ k1 : Fin D, (∑ k2 : Fin D, a₂ k2 * lam2 k2) *
                (-(μ j) * pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) * lam1 k1)) +
              W (mkEdge u (v_of c).1 j c) * S_val := by
            have h1 : ∀ k1 k2 : Fin D,
                ((μ j * a₁ k1) * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) +
                 -(μ j * a₂ k2) * pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) +
                 W (mkEdge u (v_of c).1 j c) *
                   pmSumList W (mkCol ⟨0, by omega⟩ k1 k2 (fun _ => c)) ((w₁ :: w₂ :: L_locked).erase (v_of c).1)) *
                lam1 k1 * lam2 k2 =
                (a₁ k1 * lam1 k1) * (μ j * pmSumList W (mkCol ⟨0, by omega⟩ ⟨0, by omega⟩ k2 (fun _ => c)) (w₂ :: L_locked) * lam2 k2) +
                (a₂ k2 * lam2 k2) * (-(μ j) * pmSumList W (mkCol ⟨0, by omega⟩ k1 ⟨0, by omega⟩ (fun _ => c)) (w₁ :: L_locked) * lam1 k1) +
                W (mkEdge u (v_of c).1 j c) * (pmSumList W (mkCol ⟨0, by omega⟩ k1 k2 (fun _ => c)) ((w₁ :: w₂ :: L_locked).erase (v_of c).1) * lam1 k1 * lam2 k2) := by
              intro k1 k2; ring
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k2 _; rw [← Finset.sum_mul]
              · apply Finset.sum_congr rfl; intro k1 _; rw [← Finset.sum_mul]
            · dsimp [S_val]; simp_rw [Finset.mul_sum]
          rw [hsum_split, hlam1_orth, hlam2_orth]
          simp
        -- Extract pureness of (u, v_of c) from hsum_eq!
        have hcc := hsum_eq c
        rw [if_pos rfl] at hcc
        have hWcc_nz : W (mkEdge u (v_of c).1 c c) ≠ 0 :=
          left_ne_zero_of_mul (by rw [hcc]; exact mul_ne_zero hlam1_nz hlam2_nz)
        have hS_nz : S_val ≠ 0 :=
          right_ne_zero_of_mul (by rw [hcc]; exact mul_ne_zero hlam1_nz hlam2_nz)
        refine ⟨?_, hWcc_nz⟩
        intro j a hja
        by_cases hac : a = c
        · subst hac
          have hjc : j ≠ a := hja.resolve_right (fun h => h rfl)
          have hj := hsum_eq j
          rw [if_neg hjc] at hj
          exact (mul_eq_zero.mp hj).resolve_right hS_nz
        · exact (hv_lock c).1 j a hac
