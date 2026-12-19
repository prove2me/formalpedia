-- Prove2me | solution 1 for KrennGu.eqSystem_no_solution_even_ge6_d_ge_n_sub_1
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:29:08.57592+00:00
-- url     : https://prove2.me/submissions/cea5465a-4e33-40cf-9c50-fdd2fe2e1669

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
import Theorems.hex_47.hex_96.Thm_KrennGu_krennGu_monochromatic_rigidity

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

namespace KrennGu

variable {F : Type*} [Field F]

/-- **Corollary 2 (No-Go Theorem for `D = N - 1`, all even `N ≥ 6`, any field `F`)**. -/
theorem eqSystem_no_solution_even_ge6_d_eq_n_sub_1 :
    ∀ N : ℕ, N ≥ 6 → Even N → ¬ ∃ W : WeightsN N (N - 1) F, EqSystemN N (N - 1) W := by
  classical
  intro N hN hEven ⟨W, hW⟩
  obtain ⟨c, hrigid, hnz, hinj⟩ := krennGu_monochromatic_rigidity (by omega) hEven W hW
  -- Note c u v = c v u for all u ≠ v (since W (mkEdge u v (c u v) (c u v)) ≠ 0 and mkEdge is symmetric!)
  have hc_symm : ∀ u v : Fin N, u ≠ v → c u v = c v u := by
    intro u v huv
    have h1 := hnz u v huv
    rw [mkEdge_symm u v _ _ huv] at h1
    exact (hrigid v u huv.symm _ _ h1).1
  -- Pick u0 = 0, u1 = 1, u2 = 2, and u3 ∈ {3, 4, 5} with c u2 u3 ≠ c u0 u1!
  let u0 : Fin N := ⟨0, by omega⟩
  let u1 : Fin N := ⟨1, by omega⟩
  let u2 : Fin N := ⟨2, by omega⟩
  let v3 : Fin N := ⟨3, by omega⟩
  let v4 : Fin N := ⟨4, by omega⟩
  have h34_ne : c u2 v3 ≠ c u2 v4 := fun h => by
    have hv3 : v3 ≠ u2 := by intro h'; have := congrArg Fin.val h'; simp [u2, v3] at this
    have hv4 : v4 ≠ u2 := by intro h'; have := congrArg Fin.val h'; simp [u2, v4] at this
    have := hinj u2 v3 v4 hv3 hv4 h
    have : (3 : ℕ) = 4 := congrArg Fin.val this
    omega
  obtain ⟨u3, hu3_ge, hu3_col⟩ : ∃ u3 : Fin N, 3 ≤ u3.val ∧ c u2 u3 ≠ c u0 u1 := by
    by_cases h : c u2 v3 = c u0 u1
    · exact ⟨v4, by simp [v4], fun h4 => h34_ne (h.trans h4.symm)⟩
    · exact ⟨v3, by simp [v3], h⟩
  -- Build a nodup list L of all Fin N starting with u0 :: u1 :: u2 :: u3 :: L_rest
  let L_rest : List (Fin N) := ((((List.finRange N).erase u0).erase u1).erase u2).erase u3
  have hu01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [u0, u1] at this
  have hu02 : u0 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u0, u2] at this
  have hu12 : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u1, u2] at this
  have hu03 : u0 ≠ u3 := by intro h; have := congrArg Fin.val h; simp [u0] at this; omega
  have hu13 : u1 ≠ u3 := by intro h; have := congrArg Fin.val h; simp [u1] at this; omega
  have hu23 : u2 ≠ u3 := by intro h; have := congrArg Fin.val h; simp [u2] at this; omega
  have hperm_L : (List.finRange N).Perm (u0 :: u1 :: u2 :: u3 :: L_rest) := by
    have h0 : (List.finRange N).Perm (u0 :: (List.finRange N).erase u0) :=
      List.perm_cons_erase (List.mem_finRange u0)
    have h1m : u1 ∈ (List.finRange N).erase u0 := (List.mem_erase_of_ne hu01.symm).mpr (List.mem_finRange u1)
    have h1 : ((List.finRange N).erase u0).Perm (u1 :: ((List.finRange N).erase u0).erase u1) :=
      List.perm_cons_erase h1m
    have h2m : u2 ∈ ((List.finRange N).erase u0).erase u1 :=
      (List.mem_erase_of_ne hu12.symm).mpr ((List.mem_erase_of_ne hu02.symm).mpr (List.mem_finRange u2))
    have h2 : (((List.finRange N).erase u0).erase u1).Perm (u2 :: (((List.finRange N).erase u0).erase u1).erase u2) :=
      List.perm_cons_erase h2m
    have h3m : u3 ∈ (((List.finRange N).erase u0).erase u1).erase u2 :=
      (List.mem_erase_of_ne hu23.symm).mpr ((List.mem_erase_of_ne hu13.symm).mpr
        ((List.mem_erase_of_ne hu03.symm).mpr (List.mem_finRange u3)))
    have h3 : ((((List.finRange N).erase u0).erase u1).erase u2).Perm (u3 :: L_rest) :=
      List.perm_cons_erase h3m
    exact h0.trans ((h1.trans ((h2.trans (h3.cons u2)).cons u1)).cons u0)
  let L := u0 :: u1 :: u2 :: u3 :: L_rest
  have hL_nd : L.Nodup := hperm_L.nodup_iff.mp (List.nodup_finRange N)
  have hL_even : Even L.length := by
    have : L.length = N := hperm_L.length_eq.symm.trans (List.length_finRange)
    rw [this]; exact hEven
  -- Pair consecutive elements of any even-length nodup list M and color each pair (a, b) with c a b!
  have hex_col : ∀ (M : List (Fin N)), M.Nodup → Even M.length →
      ∃ ι : Fin N → Fin (N - 1),
        (∀ a b rest, M = a :: b :: rest → ι a = c a b ∧ ι b = c a b) ∧
        (M = u0 :: u1 :: u2 :: u3 :: L_rest → ι u0 = c u0 u1 ∧ ι u2 = c u2 u3) ∧
        pmSumList W ι M ≠ 0 := by
    -- Simpler: define pairColor M inductively and prove its two properties cleanly!
    intro M hMnd hMeven
    have hpair : ∀ (k : ℕ) (M : List (Fin N)), M.length = 2 * k → M.Nodup →
        ∃ ι : Fin N → Fin (N - 1),
          (∀ (i : ℕ) (h1 : 2 * i < M.length) (h2 : 2 * i + 1 < M.length),
            ι M[2 * i] = c M[2 * i] M[2 * i + 1] ∧ ι M[2 * i + 1] = c M[2 * i] M[2 * i + 1]) ∧
          pmSumList W ι M ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro M hlen _
        have hM : M = [] := List.eq_nil_of_length_eq_zero hlen
        subst hM
        exact ⟨fun _ => ⟨0, by omega⟩, fun i h1 _ => by simp at h1, by simp [pmSumList_nil]⟩
      | succ k ih =>
        intro M hlen hndM
        match M with
        | [] => simp at hlen
        | [_] => simp at hlen; omega
        | a :: b :: rest =>
          have hnd_ab : a ≠ b := fun h => (List.nodup_cons.mp hndM).1 (h ▸ List.mem_cons_self)
          have ha_rest : a ∉ rest := fun h => (List.nodup_cons.mp hndM).1 (List.mem_cons_of_mem b h)
          have hb_rest : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hndM).2).1
          have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hndM).2).2
          have hlen_rest : rest.length = 2 * k := by simp at hlen; omega
          obtain ⟨ι_r, hι_r_idx, hι_r_nz⟩ := ih rest hlen_rest hnd_rest
          let ι : Fin N → Fin (N - 1) := fun v => if v = a ∨ v = b then c a b else ι_r v
          -- pmSumList W ι rest = pmSumList W ι_r rest (since a, b ∉ rest!)
          have hpm_rest : pmSumList W ι rest = pmSumList W ι_r rest := by
            have haux : ∀ (n' : ℕ) (R : List (Fin N)), R.length = n' → (∀ v ∈ R, ι v = ι_r v) →
                pmSumListAux W ι n' R = pmSumListAux W ι_r n' R := by
              intro n'
              induction n' using Nat.strong_induction_on with
              | h n' ihn =>
                intro R hRlen hRcong
                match n', R with
                | 0, _ => rfl
                | 1, _ => rfl
                | _ + 2, [] => rfl
                | _ + 2, [_] => rfl
                | n'' + 2, v :: vs =>
                  cases vs with
                  | nil => rfl
                  | cons w ws =>
                    simp only [pmSumListAux]
                    congr 1; apply List.map_congr_left; intro u hu
                    rw [hRcong v List.mem_cons_self, hRcong u (List.mem_cons_of_mem v hu)]
                    congr 1
                    exact ihn n'' (by omega) ((w :: ws).erase u)
                      (by rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hRlen ⊢; omega)
                      (fun z hz => hRcong z (List.mem_cons_of_mem v (List.mem_of_mem_erase hz)))
            exact haux rest.length rest rfl (fun v hv => by
              dsimp [ι]; rw [if_neg (by rintro (rfl | rfl) <;> contradiction)])
          -- In pmSumList W ι (a :: b :: rest), ONLY u = b has nonzero W (mkEdge a u (ι a) (ι u))!
          have hpm_eq : pmSumList W ι (a :: b :: rest) = W (mkEdge a b (c a b) (c a b)) * pmSumList W ι_r rest := by
            rw [pmSumList_cons_cons W ι a (b :: rest) (List.cons_ne_nil _ _)]
            simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
            have hιa : ι a = c a b := if_pos (Or.inl rfl)
            have hιb : ι b = c a b := if_pos (Or.inr rfl)
            rw [hιa, hιb, hpm_rest]
            have hrest0 : (rest.map (fun u => W (mkEdge a u (c a b) (ι u)) * pmSumList W ι ((b :: rest).erase u))).sum = 0 := by
              apply List.sum_eq_zero; intro x hx
              rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
              have hua : u ≠ a := fun h => ha_rest (h ▸ hu)
              have hub : u ≠ b := fun h => hb_rest (h ▸ hu)
              have hW0 : W (mkEdge a u (c a b) (ι u)) = 0 := by
                by_contra hnz'
                have hcol := (hrigid a u hua.symm (c a b) (ι u) hnz').1
                exact hub (hinj a u b hua hnd_ab.symm hcol.symm)
              rw [hW0, zero_mul]
            rw [hrest0, add_zero]
          refine ⟨ι, ?_, ?_⟩
          · intro i h1 h2
            cases i with
            | zero =>
              simp [ι]
            | succ i' =>
              have h1' : 2 * i' < rest.length := by simp at h1; omega
              have h2' : 2 * i' + 1 < rest.length := by simp at h2; omega
              have hm1 : rest[2 * i'] ∈ rest := List.getElem_mem h1'
              have hm2 : rest[2 * i' + 1] ∈ rest := List.getElem_mem h2'
              have hne1 : ¬ (rest[2 * i'] = a ∨ rest[2 * i'] = b) := by
                rintro (h | h)
                · exact ha_rest (h ▸ hm1)
                · exact hb_rest (h ▸ hm1)
              have hne2 : ¬ (rest[2 * i' + 1] = a ∨ rest[2 * i' + 1] = b) := by
                rintro (h | h)
                · exact ha_rest (h ▸ hm2)
                · exact hb_rest (h ▸ hm2)
              have heq1 : (a :: b :: rest)[2 * (i' + 1)] = rest[2 * i'] := by
                have : 2 * (i' + 1) = (2 * i') + 2 := by omega
                simp [this]
              have heq2 : (a :: b :: rest)[2 * (i' + 1) + 1] = rest[2 * i' + 1] := by
                have : 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 := by omega
                simp [this]
              rw [heq1, heq2]
              dsimp [ι]; rw [if_neg hne1, if_neg hne2]
              exact hι_r_idx i' h1' h2'
          · rw [hpm_eq]
            exact mul_ne_zero (hnz a b hnd_ab) hι_r_nz
    rcases hMeven with ⟨k, hk⟩
    obtain ⟨ι, hidx, hnz_pm⟩ := hpair k M (by omega) hMnd
    refine ⟨ι, ?_, ?_, hnz_pm⟩
    · intro a b rest hMeq
      subst hMeq
      have h0 := hidx 0 (by simp) (by simp)
      simpa using h0
    · intro hMeq
      subst hMeq
      have h0 := hidx 0 (by simp) (by simp)
      have h1 := hidx 1 (by simp) (by simp)
      exact ⟨by simpa using h0.1, by simpa using h1.1⟩
  obtain ⟨ι, _, hcols, hpm_nz⟩ := hex_col L hL_nd hL_even
  have ⟨hι0, hι2⟩ := hcols rfl
  -- Since ι u0 = c u0 u1 ≠ c u2 u3 = ι u2, ι is NOT monochromatic!
  have hnot_eq : ¬ allEqual ι := by
    intro hall
    exact hu3_col (by rw [← hι2, ← hι0, hall u2 u0])
  -- By EqSystemN, pmSumN N (N - 1) W ι = 0, contradicting pmSumList W ι L ≠ 0!
  have h0 : pmSumN N (N - 1) W ι = 0 := by rw [hW ι, if_neg hnot_eq]
  have hperm_eq : pmSumN N (N - 1) W ι = pmSumList W ι L :=
    pmSumList_perm W ι N (List.finRange N) L List.length_finRange (List.nodup_finRange N) hperm_L
  rw [hperm_eq] at h0
  exact hpm_nz h0



end KrennGu

open KrennGu in
theorem solution {F : Type*} [Field F] :
    ∀ N D : ℕ, N ≥ 6 → Even N → D ≥ N - 1 → ¬ ∃ W : WeightsN N D F, EqSystemN N D W := by
  intro N D hN hEven hD ⟨W, hW⟩
  -- Restrict W from D colors to N - 1 colors via Fin.castLE hD!
  let W' : WeightsN N (N - 1) F := fun e => W ⟨e.u, e.v, e.cu.castLE hD, e.cv.castLE hD⟩
  have hW' : EqSystemN N (N - 1) W' := by
    intro ι
    let ι' : Fin N → Fin D := fun v => (ι v).castLE hD
    have hpm : ∀ (k : ℕ) (L : List (Fin N)),
        pmSumListAux W' ι k L = pmSumListAux W ι' k L := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro L
        match k, L with
        | 0, _ => rfl
        | 1, _ => rfl
        | _ + 2, [] => rfl
        | _ + 2, [_] => rfl
        | k' + 2, v :: vs =>
          cases vs with
          | nil => rfl
          | cons w ws =>
            simp only [pmSumListAux]
            congr 1; apply List.map_congr_left; intro u _
            have he : W' (mkEdge v u (ι v) (ι u)) = W (mkEdge v u (ι' v) (ι' u)) := by
              dsimp [W', mkEdge, ι']; split_ifs <;> rfl
            rw [he, ih k' (by omega)]
    have heq_all : allEqual ι ↔ allEqual ι' := by
      constructor
      · intro h u v; dsimp [ι']; rw [h u v]
      · intro h u v; exact Fin.castLE_injective hD (h u v)
    change pmSumListAux W' ι (List.finRange N).length (List.finRange N) = _
    rw [hpm, show pmSumListAux W ι' (List.finRange N).length (List.finRange N) = pmSumN N D W ι' from rfl, hW ι']
    by_cases h : allEqual ι
    · rw [if_pos h, if_pos (heq_all.mp h)]
    · rw [if_neg h, if_neg (mt heq_all.mpr h)]
  exact eqSystem_no_solution_even_ge6_d_eq_n_sub_1 N hN hEven ⟨W', hW'⟩
