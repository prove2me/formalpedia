-- Prove2me | solution 1 for KrennGu.universal_color_locking
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:30:30.391333+00:00
-- url     : https://prove2.me/submissions/ea7a637f-c744-484d-aa37-e70d4c9d849d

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

section QuotientGHZNullity

variable {F : Type*} [Field F]

/-- **Quotient-GHZ Nullity Lemma (elementary explicit-vector proof, any field `F`)**:
Let `D ≥ 3`, `m ≥ 2`, `v : Fin D → F` with `∀ c, v c ≠ 0`, and `h : Fin m → Fin D → F`.
Suppose that for every choice of `lam : Fin m → Fin D → F` satisfying `∀ s, ∑ c, h s c * lam s c = 0`,
we have `∑ c, v c * ∏ s, lam s c = 0`.
Then for every `c : Fin D`, there exists `s : Fin m` such that `h s` is a nonzero multiple of `e_c`
(i.e. `h s c ≠ 0` and `∀ a ≠ c, h s a = 0`). -/
lemma quotient_ghz_nullity {D m : ℕ} (hD : 3 ≤ D) (hm : 2 ≤ m)
    (v : Fin D → F) (hv : ∀ c, v c ≠ 0)
    (h : Fin m → Fin D → F)
    (hnull : ∀ lam : Fin m → Fin D → F,
      (∀ s, ∑ c : Fin D, h s c * lam s c = 0) →
      ∑ c : Fin D, v c * ∏ s : Fin m, lam s c = 0) :
    ∀ c : Fin D, ∃ s : Fin m, h s c ≠ 0 ∧ ∀ a : Fin D, a ≠ c → h s a = 0 := by
  classical
  let K : Fin D → Prop := fun c => ∃ s : Fin m, h s c ≠ 0 ∧ ∀ a : Fin D, a ≠ c → h s a = 0
  have hex_orth : ∀ (c0 : Fin D), ¬ K c0 → ∀ s : Fin m,
      ∃ u : Fin D → F, (∑ c : Fin D, h s c * u c = 0) ∧ u c0 ≠ 0 := by
    intro c0 hnot s
    by_cases h0 : h s c0 = 0
    · refine ⟨fun c => if c = c0 then 1 else 0, ?_, by simp⟩
      simp [h0]
    · have hex_a : ∃ a : Fin D, a ≠ c0 ∧ h s a ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hnot ⟨s, h0, hno⟩
      rcases hex_a with ⟨a, hac, hsa⟩
      refine ⟨fun c => if c = c0 then h s a else if c = a then - h s c0 else 0, ?_, by simp [hsa]⟩
      have hterm : ∀ c : Fin D, h s c * (if c = c0 then h s a else if c = a then - h s c0 else 0) =
          (if c = c0 then h s c0 * h s a else 0) + (if c = a then -(h s a * h s c0) else 0) := by
        intro c
        by_cases hc1 : c = c0
        · subst hc1; simp [hac.symm]
        · by_cases hc2 : c = a
          · subst hc2; simp [hc1, mul_comm]
          · simp [hc1, hc2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  have hsupp_nz : ∀ (c0 : Fin D), ¬ K c0 → ∀ s : Fin m, h s c0 ≠ 0 := by
    intro c0 hnot s hs0
    choose u hu_orth hu_nz using hex_orth c0 hnot
    let lam : Fin m → Fin D → F := fun t c =>
      if t = s then (if c = c0 then 1 else 0) else u t c
    have hlam_orth : ∀ t : Fin m, ∑ c : Fin D, h t c * lam t c = 0 := by
      intro t
      by_cases hts : t = s
      · subst hts; simp [lam, hs0]
      · simp [lam, hts, hu_orth t]
    have hsum0 := hnull lam hlam_orth
    have honly : ∑ c : Fin D, v c * ∏ t : Fin m, lam t c = v c0 * ∏ t : Fin m, lam t c0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
      have hrest : ∑ c ∈ Finset.univ.erase c0, v c * ∏ t : Fin m, lam t c = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hprod0 : ∏ t : Fin m, lam t c = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [lam, Finset.ne_of_mem_erase hc])
        rw [hprod0, mul_zero]
      rw [hrest, add_zero]
    rw [honly] at hsum0
    have hprod_nz : ∏ t : Fin m, lam t c0 ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro t _
      by_cases hts : t = s
      · subst hts; simp [lam]
      · simp [lam, hts, hu_nz t]
    exact mul_ne_zero (hv c0) hprod_nz hsum0
  -- Now prove ∀ c, K c by contradiction!
  intro c_target
  by_contra hnot_target
  -- First, show ∀ c : Fin D, ¬ K c!
  -- (If K c' held, pick w0 with h w0 c' ≠ 0 and ∀ a ≠ c', h w0 a = 0; then h w0 c_target = 0, contradicting hsupp_nz!)
  have hall_notK : ∀ c : Fin D, ¬ K c := by
    intro c hKc
    have hcc : c ≠ c_target := fun h => hnot_target (h ▸ hKc)
    rcases hKc with ⟨w0, _, hw0_zero⟩
    exact hsupp_nz c_target hnot_target w0 (hw0_zero c_target hcc.symm)
  -- Therefore h s c ≠ 0 for ALL s : Fin m and ALL c : Fin D!
  have hall_nz : ∀ (s : Fin m) (c : Fin D), h s c ≠ 0 :=
    fun s c => hsupp_nz c (hall_notK c) s
  -- Pick 3 distinct colors c0=0, c1=1, c2=2 and vertex s0=0 ∈ Fin m (m ≥ 2)!
  let c0 : Fin D := ⟨0, by omega⟩
  let c1 : Fin D := ⟨1, by omega⟩
  let c2 : Fin D := ⟨2, by omega⟩
  let s0 : Fin m := ⟨0, by omega⟩
  let s1 : Fin m := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by intro heq; have := congrArg Fin.val heq; simp [c0, c1] at this
  have hc02 : c0 ≠ c2 := by intro heq; have := congrArg Fin.val heq; simp [c0, c2] at this
  have hc12 : c1 ≠ c2 := by intro heq; have := congrArg Fin.val heq; simp [c1, c2] at this
  have hs01 : s0 ≠ s1 := by intro heq; have := congrArg Fin.val heq; simp [s0, s1] at this
  let lam : Fin m → Fin D → F := fun t c =>
    if t = s0 then (if c = c0 then h t c2 else if c = c2 then - h t c0 else 0)
    else (if c = c1 then h t c2 else if c = c2 then - h t c1 else 0)
  have hlam_orth : ∀ t : Fin m, ∑ c : Fin D, h t c * lam t c = 0 := by
    intro t
    by_cases hts : t = s0
    · subst t
      have hterm : ∀ c : Fin D, h s0 c * lam s0 c =
          (if c = c0 then h s0 c0 * h s0 c2 else 0) + (if c = c2 then -(h s0 c2 * h s0 c0) else 0) := by
        intro c; dsimp [lam]
        by_cases h1 : c = c0
        · subst h1; simp [hc02]
        · by_cases h2 : c = c2
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · have hterm : ∀ c : Fin D, h t c * lam t c =
          (if c = c1 then h t c1 * h t c2 else 0) + (if c = c2 then -(h t c2 * h t c1) else 0) := by
        intro c; dsimp [lam]; rw [if_neg hts]
        by_cases h1 : c = c1
        · subst h1; simp [hc12]
        · by_cases h2 : c = c2
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hsum0 := hnull lam hlam_orth
  have honly : ∑ c : Fin D, v c * ∏ t : Fin m, lam t c = v c2 * ∏ t : Fin m, lam t c2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c2)]
    have hrest : ∑ c ∈ Finset.univ.erase c2, v c * ∏ t : Fin m, lam t c = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      have hcc2 : c ≠ c2 := Finset.ne_of_mem_erase hc
      have hprod0 : ∏ t : Fin m, lam t c = 0 := by
        by_cases hcc0 : c = c0
        · exact Finset.prod_eq_zero (Finset.mem_univ s1)
            (by dsimp [lam]; simp [hs01.symm, hcc0, hc01, hc02])
        · exact Finset.prod_eq_zero (Finset.mem_univ s0)
            (by dsimp [lam]; simp [hcc0, hcc2])
      rw [hprod0, mul_zero]
    rw [hrest, add_zero]
  rw [honly] at hsum0
  have hprod_nz : ∏ t : Fin m, lam t c2 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro t _
    by_cases hts : t = s0
    · dsimp [lam]; simp [hts, hc02.symm]; exact hall_nz s0 c0
    · dsimp [lam]; simp [hts, hc12.symm]; exact hall_nz t c1
  exact mul_ne_zero (hv c2) hprod_nz hsum0

end QuotientGHZNullity

end KrennGu

namespace KrennGu

variable {F : Type*} [Field F] [Infinite F]


/-- Over an infinite field `F`, given a finite family of nonzero linear forms on `Fin D → F`,
there exists a point `x : Fin D → F` with all coordinates nonzero where every linear form is nonzero. -/
lemma exists_moment_point_nonvanishing {D : ℕ} {ι : Type*} (S : Finset ι)
    (a : ι → Fin D → F) (ha : ∀ i ∈ S, ∃ j : Fin D, a i j ≠ 0) :
    ∃ x : Fin D → F, (∀ j : Fin D, x j ≠ 0) ∧ ∀ i ∈ S, ∑ j : Fin D, a i j * x j ≠ 0 := by
  classical
  let poly : ι → Polynomial F := fun i =>
    ∑ j : Fin D, Polynomial.C (a i j) * Polynomial.X ^ j.val
  have hpoly_nz : ∀ i ∈ S, poly i ≠ 0 := by
    intro i hi h0
    rcases ha i hi with ⟨j0, hj0⟩
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff j0.val) h0
    simp only [poly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hcoeff
    have hsum : ∑ j : Fin D, a i j * (if j0.val = j.val then (1 : F) else 0) = a i j0 := by
      have hterm : ∀ j : Fin D, a i j * (if j0.val = j.val then (1 : F) else 0) =
          if j = j0 then a i j0 else 0 := by
        intro j
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hval : j0.val ≠ j.val := fun hv => hjj (Fin.ext hv.symm)
          simp [hjj, hval]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hcoeff
    exact hj0 hcoeff
  let P : Polynomial F := Polynomial.X * ∏ i ∈ S, poly i
  have hP_nz : P ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Finset.prod_ne_zero_iff.mpr hpoly_nz)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hPt : P.eval t ≠ 0 := by
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_nz]
    exact h0
  simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hPt
  have ht_nz : t ≠ 0 := left_ne_zero_of_mul hPt
  have hprod_nz : ∏ i ∈ S, (poly i).eval t ≠ 0 := right_ne_zero_of_mul hPt
  refine ⟨fun j => t ^ j.val, fun j => pow_ne_zero j.val ht_nz, ?_⟩
  intro i hi
  have hpi := Finset.prod_ne_zero_iff.mp hprod_nz i hi
  simpa [poly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using hpi



end KrennGu

open KrennGu in
theorem solution {F : Type*} [Field F] [Infinite F] {N D : ℕ} (hN : 4 ≤ N) (hD : 3 ≤ D)
    (W : WeightsN N D F) (hW : EqSystemN N D W) :
    ∀ u : Fin N, ∃ v_of : Fin D ↪ {v : Fin N // v ≠ u},
      ∀ c : Fin D,
        (∀ j a : Fin D, a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin D, W (mkEdge u (v_of c).1 j c) ≠ 0) := by
  classical
  intro u
  let m := N - 1
  have hm : 2 ≤ m := by omega
  have hN_eq : m + 1 = N := by omega
  let emb : Fin m → Fin N := fun s => ((u.cast hN_eq.symm).succAbove s).cast hN_eq
  have hemb_ne : ∀ s : Fin m, emb s ≠ u := by
    intro s h
    have h1 : (u.cast hN_eq.symm).succAbove s = u.cast hN_eq.symm := by
      apply Fin.ext; simpa [emb] using congrArg Fin.val h
    exact Fin.succAbove_ne (u.cast hN_eq.symm) s h1
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 h
    have h1 : (u.cast hN_eq.symm).succAbove s1 = (u.cast hN_eq.symm).succAbove s2 := by
      apply Fin.ext; simpa [emb] using congrArg Fin.val h
    exact Fin.succAbove_right_injective h1
  let L_rest : List (Fin N) := (List.finRange m).map emb
  have hL_perm : (List.finRange N).Perm (u :: L_rest) := by
    have hnd1 : (List.finRange N).Nodup := List.nodup_finRange N
    have hnd2 : (u :: L_rest).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, (List.nodup_finRange m).map hemb_inj⟩
      intro hmem; rcases List.mem_map.mp hmem with ⟨s, _, hs⟩; exact hemb_ne s hs
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro v
    simp only [L_rest, List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
    by_cases hv : v = u
    · exact Or.inl hv
    · right
      have hv' : v.cast hN_eq.symm ≠ u.cast hN_eq.symm := fun h => hv (by
        apply Fin.ext; simpa using congrArg Fin.val h)
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hv'
      exact ⟨s, by apply Fin.ext; simpa [emb] using congrArg Fin.val hs⟩
  -- Build coloring extension extCol j f : Fin N → Fin D
  let extCol (j : Fin D) (f : Fin m → Fin D) : Fin N → Fin D := fun v =>
    if hv : v = u then j
    else f (Classical.choose (Fin.exists_succAbove_eq (show v.cast hN_eq.symm ≠ u.cast hN_eq.symm from
      fun h => hv (by apply Fin.ext; simpa using congrArg Fin.val h))))
  have hext_u : ∀ j f, extCol j f u = j := fun j f => dif_pos rfl
  have hext_emb : ∀ j f s, extCol j f (emb s) = f s := by
    intro j f s
    dsimp [extCol]; rw [dif_neg (hemb_ne s)]
    congr 1
    have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
      (show (emb s).cast hN_eq.symm ≠ u.cast hN_eq.symm from fun h => hemb_ne s (by
        apply Fin.ext; simpa using congrArg Fin.val h)))
    have hemb_c : (emb s).cast hN_eq.symm = (u.cast hN_eq.symm).succAbove s := by
      apply Fin.ext; simp [emb]
    exact Fin.succAbove_right_injective (hspec.trans hemb_c)
  -- pmSumList depends only on ι restricted to L
  have hpm_congr : ∀ (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
      (∀ v ∈ L, ι₁ v = ι₂ v) → pmSumList W ι₁ L = pmSumList W ι₂ L := by
    intro L
    have haux : ∀ (k : ℕ) (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin D),
        L.length = k → (∀ v ∈ L, ι₁ v = ι₂ v) → pmSumListAux W ι₁ k L = pmSumListAux W ι₂ k L := by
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
          | cons w ws =>
            simp only [pmSumListAux]
            congr 1; apply List.map_congr_left; intro z hz
            rw [hcong v List.mem_cons_self, hcong z (List.mem_cons_of_mem v hz)]
            congr 1
            exact ihk k' (by omega) ((w :: ws).erase z) ι₁ ι₂
              (by rw [List.length_erase_of_mem hz]; simp only [List.length_cons] at hlen ⊢; omega)
              (fun y hy => hcong y (List.mem_cons_of_mem v (List.mem_of_mem_erase hy)))
    exact fun ι₁ ι₂ h => haux L.length L ι₁ ι₂ rfl h
  -- Contraction identity: for ANY lam0 : Fin D → F and lam : Fin m → Fin D → F,
  -- if ∀ s, ∑ a, (∑ j, W (mkEdge u (emb s) j a) * lam0 j) * lam s a = 0,
  -- then ∑ c, lam0 c * ∏ s, lam s c = 0!
  have hcontract : ∀ (lam0 : Fin D → F) (lam : Fin m → Fin D → F),
      (∀ s : Fin m, ∑ a : Fin D, (∑ j : Fin D, W (mkEdge u (emb s) j a) * lam0 j) * lam s a = 0) →
      ∑ c : Fin D, lam0 c * ∏ s : Fin m, lam s c = 0 := by
    intro lam0 lam horth
    -- Step 1: ∑ j, ∑ f, pmSumN W (extCol j f) * lam0 j * ∏ s, lam s (f s) = ∑ c, lam0 c * ∏ s, lam s c
    have hlhs : ∑ j : Fin D, ∑ f : Fin m → Fin D,
        pmSumN N D W (extCol j f) * lam0 j * ∏ s : Fin m, lam s (f s) =
        ∑ c : Fin D, lam0 c * ∏ s : Fin m, lam s c := by
      apply Finset.sum_congr rfl; intro j _
      have hterm : ∀ f : Fin m → Fin D,
          pmSumN N D W (extCol j f) * lam0 j * ∏ s : Fin m, lam s (f s) =
            if f = fun _ => j then lam0 j * ∏ s : Fin m, lam s j else 0 := by
        intro f
        rw [hW (extCol j f)]
        by_cases hfj : f = fun _ => j
        · subst hfj
          have hall : allEqual (extCol j (fun _ => j)) := by
            intro x y
            have hx : extCol j (fun _ => j) x = j := by dsimp [extCol]; simp
            have hy : extCol j (fun _ => j) y = j := by dsimp [extCol]; simp
            rw [hx, hy]
          simp [hall]
        · have hnot : ¬ allEqual (extCol j f) := by
            intro hall; apply hfj; funext s
            have := hall (emb s) u; rwa [hext_emb, hext_u] at this
          simp [hnot, hfj]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hlhs]
    -- Step 2: expand pmSumN by matching u with emb s
    have hpm_exp : ∀ j f, pmSumN N D W (extCol j f) =
        ∑ s : Fin m, W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) := by
      intro j f
      dsimp [pmSumN]
      rw [pmSumList_perm W (extCol j f) N (List.finRange N) (u :: L_rest)
            List.length_finRange (List.nodup_finRange N) hL_perm]
      have hL_ne : L_rest ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [L_rest] at this; omega
      rw [pmSumList_cons_cons W (extCol j f) u L_rest hL_ne]
      dsimp [L_rest]; rw [List.map_map, (Fin.sum_univ_def _).symm]
      apply Finset.sum_congr rfl; intro s _
      dsimp [Function.comp_apply]; rw [hext_u, hext_emb]
    have hexp2 : ∑ j : Fin D, ∑ f : Fin m → Fin D,
        pmSumN N D W (extCol j f) * lam0 j * ∏ s : Fin m, lam s (f s) =
        ∑ s : Fin m, ∑ j : Fin D, ∑ f : Fin m → Fin D,
          W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) *
            lam0 j * ∏ t : Fin m, lam t (f t) := by
      simp_rw [hpm_exp, Finset.sum_mul]
      calc ∑ j : Fin D, ∑ f : Fin m → Fin D, ∑ s : Fin m,
              W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) *
                lam0 j * ∏ t : Fin m, lam t (f t)
          = ∑ j : Fin D, ∑ s : Fin m, ∑ f : Fin m → Fin D,
              W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) *
                lam0 j * ∏ t : Fin m, lam t (f t) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ s : Fin m, ∑ j : Fin D, ∑ f : Fin m → Fin D,
              W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) *
                lam0 j * ∏ t : Fin m, lam t (f t) := Finset.sum_comm
    rw [hexp2]
    apply Finset.sum_eq_zero; intro s _
    -- Split f : Fin m → Fin D into (a : Fin D) × (f' : {t // t ≠ s} → Fin D)
    let eSplit : (Fin D × ({t : Fin m // t ≠ s} → Fin D)) ≃ (Fin m → Fin D) :=
      { toFun := fun p t => if h : t = s then p.1 else p.2 ⟨t, h⟩
        invFun := fun f => (f s, fun t => f t.1)
        left_inv := fun ⟨a, f'⟩ => Prod.ext (by simp) (funext fun t => by simp [t.2])
        right_inv := fun f => by funext t; by_cases h : t = s <;> simp [h] }
    have hsplit : ∀ j : Fin D,
        ∑ f : Fin m → Fin D,
          W (mkEdge u (emb s) j (f s)) * pmSumList W (extCol j f) (L_rest.erase (emb s)) *
            lam0 j * ∏ t : Fin m, lam t (f t) =
        ∑ f' : {t : Fin m // t ≠ s} → Fin D,
          (pmSumList W (extCol ⟨0, by omega⟩ (fun t => if h : t = s then ⟨0, by omega⟩ else f' ⟨t, h⟩))
            (L_rest.erase (emb s)) * ∏ t ∈ Finset.univ.erase s, lam t (if h : t = s then ⟨0, by omega⟩ else f' ⟨t, h⟩)) *
          ∑ a : Fin D, W (mkEdge u (emb s) j a) * lam0 j * lam s a := by
      intro j
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      have hf_s : eSplit (a, f') s = a := by simp [eSplit]
      have hpm_eq : pmSumList W (extCol j (eSplit (a, f'))) (L_rest.erase (emb s)) =
          pmSumList W (extCol ⟨0, by omega⟩ (fun t => if h : t = s then ⟨0, by omega⟩ else f' ⟨t, h⟩))
            (L_rest.erase (emb s)) := by
        apply hpm_congr; intro v hv
        have hnd_L : L_rest.Nodup := (List.nodup_finRange m).map hemb_inj
        have hv_ne : v ≠ emb s := ((hnd_L.mem_erase_iff).mp hv).1
        rcases List.mem_map.mp (List.mem_of_mem_erase hv) with ⟨t, _, rfl⟩
        have hts : t ≠ s := fun h => hv_ne (congrArg emb h)
        rw [hext_emb j (eSplit (a, f')) t,
            hext_emb ⟨0, by omega⟩ (fun r => if h : r = s then ⟨0, by omega⟩ else f' ⟨r, h⟩) t]
        simp [eSplit, hts]
      have hprod_eq : (∏ t : Fin m, lam t (eSplit (a, f') t)) =
          lam s a * ∏ t ∈ Finset.univ.erase s, lam t (if h : t = s then ⟨0, by omega⟩ else f' ⟨t, h⟩) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hf_s]
        congr 1; apply Finset.prod_congr rfl; intro t ht
        simp [eSplit, Finset.ne_of_mem_erase ht]
      rw [hf_s, hpm_eq, hprod_eq]; ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro f' _
    rw [← Finset.mul_sum]
    have hinner : ∑ j : Fin D, ∑ a : Fin D, W (mkEdge u (emb s) j a) * lam0 j * lam s a = 0 := by
      rw [Finset.sum_comm]
      have hfact : ∀ a : Fin D, ∑ j : Fin D, W (mkEdge u (emb s) j a) * lam0 j * lam s a =
          (∑ j : Fin D, W (mkEdge u (emb s) j a) * lam0 j) * lam s a :=
        fun a => (Finset.sum_mul _ _ _).symm
      simp_rw [hfact]
      exact horth s
    rw [hinner, mul_zero]
  -- Now prove: for every c : Fin D, ∃ s : Fin m with W(u, emb s, j, a) = 0 for all a ≠ c, and ∃ j, W(u, emb s, j, c) ≠ 0!
  have hex_s : ∀ c : Fin D, ∃ s : Fin m,
      (∀ j a : Fin D, a ≠ c → W (mkEdge u (emb s) j a) = 0) ∧
      (∃ j : Fin D, W (mkEdge u (emb s) j c) ≠ 0) := by
    intro c
    by_contra hno
    push Not at hno
    -- Partition Fin m into those with ∃ a ≠ c, ∃ j, W(u, emb s, j, a) ≠ 0 (called S_bad),
    -- and those with ∀ j, W(u, emb s, j, c) = 0.
    let isBad : Fin m → Prop := fun s => ∃ a : Fin D, a ≠ c ∧ ∃ j : Fin D, W (mkEdge u (emb s) j a) ≠ 0
    let S_bad : Finset (Fin m) := Finset.univ.filter (fun s => isBad s)
    let badA : Fin m → Fin D := fun s =>
      if h : isBad s then Classical.choose h else c
    have hbadA_spec : ∀ s ∈ S_bad, badA s ≠ c ∧ ∃ j : Fin D, W (mkEdge u (emb s) j (badA s)) ≠ 0 := by
      intro s hs
      have hbd : isBad s := (Finset.mem_filter.mp hs).2
      dsimp [badA]; rw [dif_pos hbd]
      exact Classical.choose_spec hbd
    obtain ⟨lam0, hlam0_nz, hlam0_bad⟩ := exists_moment_point_nonvanishing S_bad
      (fun s j => W (mkEdge u (emb s) j (badA s)))
      (fun s hs => (hbadA_spec s hs).2)
    -- Apply quotient_ghz_nullity to lam0!
    have hq := quotient_ghz_nullity hD hm lam0 hlam0_nz
      (fun s a => ∑ j : Fin D, W (mkEdge u (emb s) j a) * lam0 j)
      (fun lam horth => hcontract lam0 lam horth) c
    rcases hq with ⟨s, hs_c_nz, hs_other_zero⟩
    by_cases hbd : isBad s
    · have hs_mem : s ∈ S_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hbd⟩
      have hne := (hbadA_spec s hs_mem).1
      exact hlam0_bad s hs_mem (hs_other_zero (badA s) hne)
    · have hall0 : ∀ j a : Fin D, a ≠ c → W (mkEdge u (emb s) j a) = 0 := by
        intro j a hac
        by_contra hnz
        exact hbd ⟨a, hac, j, hnz⟩
      have hc0 : ∀ j : Fin D, W (mkEdge u (emb s) j c) = 0 := hno s hall0
      have hsum0 : ∑ j : Fin D, W (mkEdge u (emb s) j c) * lam0 j = 0 := by
        apply Finset.sum_eq_zero; intro j _; rw [hc0 j, zero_mul]
      exact hs_c_nz hsum0
  choose s_of hs_zero hs_nz using hex_s
  have hs_inj : Function.Injective s_of := by
    intro c1 c2 heq
    by_contra hne
    rcases hs_nz c1 with ⟨j, hj⟩
    have h0 := hs_zero c2 j c1 hne
    rw [← heq] at h0
    exact hj h0
  refine ⟨⟨fun c => ⟨emb (s_of c), hemb_ne (s_of c)⟩, fun c1 c2 h => ?_⟩, ?_⟩
  · have h1 : emb (s_of c1) = emb (s_of c2) := congrArg Subtype.val h
    exact hs_inj (hemb_inj h1)
  · intro c
    exact ⟨hs_zero c, hs_nz c⟩
