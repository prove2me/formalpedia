-- Prove2me | Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
-- name    : KrennGu_NoGo64_Core
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-18T20:36:33.72612+00:00
-- url     : https://prove2.me/theorems/2605f9eb-e756-541b-a07b-a0be54028c45
-- title:
--   Support propagation for the $(6,4)$ Krenn--Gu system
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   This file specializes to $N=6$, $D=4$. It lists the 15 edges and 15 perfect matchings of $K_6$, encodes the possible and forced supports of a weighting as bit masks, and defines a checker for support-propagation traces. Its supporting lemmas prove invariance under vertex and colour permutations and soundness of the checker:
--
--   $$\text{accepted trace}\ \Longrightarrow\ \text{no solution of }\mathcal E(6,4)\text{ has that support state.}$$
--
--   It is the common foundation of the 32 pure-core class theorems.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_6_4_NO_GO.md, support checker. Equation system as in arXiv:2611.26300.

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

set_option autoImplicit false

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

/-!
# End-to-End Lean 4 Core for the (N = 6, D = 4) Krenn-Gu No-Go Theorem

This module builds the complete bridge from our Lean-verified Theorem B
(`KrennGu.pure_edge_rigidity_d_eq_n_sub_2`) to a decidable, kernel-verified
bitmask refutation checker for `(N = 6, D = 4)` over any infinite field `F`:

1. `eqSystemN_6_4_relabel`: invariance of `EqSystemN 6 4 W` under `S_6 × S_4`.
2. `pmSumN_6_eq_sum15`: exact expansion of `pmSumN 6 4 W ι` as the explicit 15-term
   sum over all 15 perfect matchings of `K_6`.
3. `pureCore_of_eqSystem_6_4`: extracts the Pure-Core bitmask `(S, M)` and proves
   `StateSound W (initMask S M) (initForced M)` directly from Theorem B.
4. `checkTrace_sound`: proves soundness of the 4-instruction bitmask refutation
   checker `checkTrace` against `EqSystemN 6 4 W`.
-/

namespace KrennGu

namespace NoGo64

/-! ## Section 1: Explicit Combinatorics of K_6 (15 edges, 15 PMs, 6 color pairs) -/

/-- The 15 edges of K_6 in lexicographic order `(r, s)` with `r < s`. -/
def edgeOf : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 1)
  | ⟨1, _⟩  => (0, 2)
  | ⟨2, _⟩  => (0, 3)
  | ⟨3, _⟩  => (0, 4)
  | ⟨4, _⟩  => (0, 5)
  | ⟨5, _⟩  => (1, 2)
  | ⟨6, _⟩  => (1, 3)
  | ⟨7, _⟩  => (1, 4)
  | ⟨8, _⟩  => (1, 5)
  | ⟨9, _⟩  => (2, 3)
  | ⟨10, _⟩ => (2, 4)
  | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4)
  | ⟨13, _⟩ => (3, 5)
  | ⟨14, _⟩ => (4, 5)

/-- The 15 perfect matchings of K_6, each as a triple of edge indices in `Fin 15`. -/
def pmEdges : Fin 15 → Fin 15 × Fin 15 × Fin 15
  | ⟨0, _⟩  => (0, 9, 14)   -- (0,1)(2,3)(4,5)
  | ⟨1, _⟩  => (0, 10, 13)  -- (0,1)(2,4)(3,5)
  | ⟨2, _⟩  => (0, 11, 12)  -- (0,1)(2,5)(3,4)
  | ⟨3, _⟩  => (1, 6, 14)   -- (0,2)(1,3)(4,5)
  | ⟨4, _⟩  => (1, 7, 13)   -- (0,2)(1,4)(3,5)
  | ⟨5, _⟩  => (1, 8, 12)   -- (0,2)(1,5)(3,4)
  | ⟨6, _⟩  => (2, 5, 14)   -- (0,3)(1,2)(4,5)
  | ⟨7, _⟩  => (2, 7, 11)   -- (0,3)(1,4)(2,5)
  | ⟨8, _⟩  => (2, 8, 10)   -- (0,3)(1,5)(2,4)
  | ⟨9, _⟩  => (3, 5, 13)   -- (0,4)(1,2)(3,5)
  | ⟨10, _⟩ => (3, 6, 11)   -- (0,4)(1,3)(2,5)
  | ⟨11, _⟩ => (3, 8, 9)    -- (0,4)(1,5)(2,3)
  | ⟨12, _⟩ => (4, 5, 12)   -- (0,5)(1,2)(3,4)
  | ⟨13, _⟩ => (4, 6, 10)   -- (0,5)(1,3)(2,4)
  | ⟨14, _⟩ => (4, 7, 9)    -- (0,5)(1,4)(2,3)

/-- The 6 unordered pairs of colors in `Fin 4`. -/
def pairOf : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

def inPair (p : Fin 6) (c : Fin 4) : Bool :=
  let ab := pairOf p
  decide (c = ab.1 ∨ c = ab.2)

/-- Decode base-4 coloring `col : Nat` (0 ≤ col < 4096) at vertex `v : Fin 6`. -/
def decodeCol (col : Nat) (v : Fin 6) : Fin 4 :=
  ⟨(col / (4 ^ (5 - v.1))) % 4, Nat.mod_lt _ (by omega)⟩

/-- Bit position in 240-bit state for edge `ei : Fin 15` and colors `a, b : Fin 4`. -/
def bitPos (ei : Fin 15) (a b : Fin 4) : Nat :=
  ei.1 * 16 + a.1 * 4 + b.1

/-- Weight of edge `ei : Fin 15` under coloring `ι : Fin 6 → Fin 4`. -/
def edgeWeightAt {F : Type*} (W : WeightsN 6 4 F) (ι : Fin 6 → Fin 4) (ei : Fin 15) : F :=
  let rs := edgeOf ei
  W (mkEdge rs.1 rs.2 (ι rs.1) (ι rs.2))

/-- Weight of perfect matching `p : Fin 15` under coloring `ι : Fin 6 → Fin 4`. -/
def pmWeight {F : Type*} [CommRing F] (W : WeightsN 6 4 F) (ι : Fin 6 → Fin 4) (p : Fin 15) : F :=
  let (e0, e1, e2) := pmEdges p
  edgeWeightAt W ι e0 * (edgeWeightAt W ι e1 * edgeWeightAt W ι e2)

/-- Exact 15-term expansion of `pmSumN 6 4 W ι`. -/
theorem pmSumN_6_eq_sum15 {F : Type*} [CommRing F] (W : WeightsN 6 4 F) (ι : Fin 6 → Fin 4) :
    pmSumN 6 4 W ι = ∑ p : Fin 15, pmWeight W ι p := by
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have hfr15 : List.finRange 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  dsimp [pmSumN, pmSumList]
  rw [hfr, Fin.sum_univ_def, hfr15]
  change pmSumListAux W ι 6 [0, 1, 2, 3, 4, 5] = _
  simp [pmSumListAux, pmWeight, pmEdges, edgeWeightAt, edgeOf]
  ring

/-! ## Section 2: Symmetry Invariance under S_6 × S_4 -/

/-- Relabel `W` by vertex permutation `pv : Equiv.Perm (Fin 6)` and color permutation `pc : Equiv.Perm (Fin 4)`. -/
def relabelW {F : Type*} (W : WeightsN 6 4 F) (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4)) :
    WeightsN 6 4 F :=
  fun e => W (mkEdge (pv e.u) (pv e.v) (pc e.cu) (pc e.cv))

lemma relabelW_mkEdge {F : Type*} (W : WeightsN 6 4 F)
    (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4))
    (u v : Fin 6) (a b : Fin 4) (huv : u ≠ v) :
    relabelW W pv pc (mkEdge u v a b) = W (mkEdge (pv u) (pv v) (pc a) (pc b)) := by
  dsimp only [relabelW]
  by_cases h : u.val ≤ v.val
  · have hmk : mkEdge u v a b = ⟨u, v, a, b⟩ := by dsimp [mkEdge]; rw [if_pos h]
    rw [hmk]
  · have hmk : mkEdge u v a b = ⟨v, u, b, a⟩ := by dsimp [mkEdge]; rw [if_neg h]
    rw [hmk]
    exact congrArg W (KrennGu.mkEdge_symm (pv v) (pv u) (pc b) (pc a) (fun heq => huv (pv.injective heq.symm)))

lemma pmSumList_relabel {F : Type*} [CommRing F] (W : WeightsN 6 4 F)
    (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4)) :
    ∀ (k : ℕ) (L : List (Fin 6)) (ι : Fin 6 → Fin 4),
      L.length = k → L.Nodup →
      pmSumListAux (relabelW W pv pc) ι k L =
      pmSumListAux W (fun x => pc (ι (pv.symm x))) k (L.map pv) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L ι hlen hnd
    match k with
    | 0 =>
      cases L with
      | nil => rfl
      | cons _ _ => simp at hlen
    | 1 =>
      cases L with
      | nil => simp at hlen
      | cons _ tl =>
        cases tl with
        | nil => rfl
        | cons _ _ => simp at hlen
    | k' + 2 =>
      cases L with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => simp at hlen
        | cons v vs =>
          have hmap : (u :: v :: vs).map pv = pv u :: (v :: vs).map pv := rfl
          rw [hmap]
          have hcons : (v :: vs).map pv = pv v :: vs.map pv := rfl
          rw [hcons]
          simp only [pmSumListAux]
          rw [← hcons, List.map_map]
          congr 1
          apply List.map_congr_left
          intro w hw
          have huw : u ≠ w := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hw)
          simp only [Function.comp_apply, relabelW_mkEdge W pv pc u w _ _ huw, Equiv.symm_apply_apply]
          congr 1
          have hlen_er : ((v :: vs).erase w).length = k' := by
            rw [List.length_erase_of_mem hw]
            simp only [List.length_cons] at hlen ⊢; omega
          have hnd_er : ((v :: vs).erase w).Nodup := (List.nodup_cons.mp hnd).2.erase w
          have her_map : ∀ (M : List (Fin 6)), (M.map pv).erase (pv w) = (M.erase w).map pv := by
            intro M
            induction M with
            | nil => rfl
            | cons a as ihM =>
              by_cases haw : a = w
              · subst haw; simp [List.erase_cons_head]
              · have hpv : pv a ≠ pv w := fun h => haw (pv.injective h)
                rw [List.map_cons, List.erase_cons_tail (by rw [beq_iff_eq]; exact hpv),
                    List.erase_cons_tail (by rw [beq_iff_eq]; exact haw), List.map_cons, ihM]
          rw [her_map (v :: vs)]
          exact ih k' (by omega) ((v :: vs).erase w) ι hlen_er hnd_er

theorem eqSystemN_6_4_relabel {F : Type*} [CommRing F] (W : WeightsN 6 4 F)
    (pv : Equiv.Perm (Fin 6)) (pc : Equiv.Perm (Fin 4))
    (hW : EqSystemN 6 4 W) :
    EqSystemN 6 4 (relabelW W pv pc) := by
  intro ι
  dsimp [pmSumN, pmSumList]
  rw [List.length_finRange]
  rw [pmSumList_relabel W pv pc 6 (List.finRange 6) ι List.length_finRange (List.nodup_finRange 6)]
  have hperm : ((List.finRange 6).map pv).Perm (List.finRange 6) := by
    rw [List.perm_iff_count]
    intro x
    have hnd1 : ((List.finRange 6).map pv).Nodup := (List.nodup_finRange 6).map pv.injective
    have hnd2 : (List.finRange 6).Nodup := List.nodup_finRange 6
    have hmem1 : x ∈ (List.finRange 6).map pv := by
      rw [List.mem_map]; exact ⟨pv.symm x, List.mem_finRange _, pv.apply_symm_apply x⟩
    have hmem2 : x ∈ List.finRange 6 := List.mem_finRange x
    rw [List.count_eq_one_of_mem hnd1 hmem1, List.count_eq_one_of_mem hnd2 hmem2]
  have hlen1 : ((List.finRange 6).map pv).length = 6 := by simp
  have hnd1 : ((List.finRange 6).map pv).Nodup := (List.nodup_finRange 6).map pv.injective
  have hpm_eq : pmSumListAux W (fun x => pc (ι (pv.symm x))) 6 ((List.finRange 6).map pv) =
      pmSumList W (fun x => pc (ι (pv.symm x))) ((List.finRange 6).map pv) := by
    dsimp [pmSumList]; rw [hlen1]
  rw [hpm_eq]
  rw [pmSumList_perm W (fun x => pc (ι (pv.symm x))) 6 ((List.finRange 6).map pv) (List.finRange 6)
        hlen1 hnd1 hperm]
  have heq := hW (fun x => pc (ι (pv.symm x)))
  dsimp [pmSumN] at heq
  rw [heq]
  have hall : allEqual (fun x => pc (ι (pv.symm x))) ↔ allEqual ι := by
    constructor
    · intro h x y
      exact pc.injective (by simpa using h (pv x) (pv y))
    · intro h x y
      exact congrArg pc (h (pv.symm x) (pv.symm y))
  exact if_congr hall rfl rfl

/-! ## Section 3: Bitmask State, Soundness, and 4-Instruction Refutation Checker -/

/-- `StateSound W mask forced` means every `false` bit of `mask` is provably zero in `W`,
    and every `true` bit of `forced` is provably nonzero in `W`. -/
def StateSound {F : Type*} [Zero F] (W : WeightsN 6 4 F) (mask forced : Nat) : Prop :=
  (∀ (ei : Fin 15) (a b : Fin 4),
    Nat.testBit mask (bitPos ei a b) = false →
    W (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) = 0) ∧
  (∀ (ei : Fin 15) (a b : Fin 4),
    Nat.testBit forced (bitPos ei a b) = true →
    W (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) ≠ 0)

/-- The 3 bit positions of PM `p` under coloring `ι`. -/
def pmBitPos (ι : Fin 6 → Fin 4) (p : Fin 15) : Nat × Nat × Nat :=
  let (e0, e1, e2) := pmEdges p
  let r0 := edgeOf e0; let r1 := edgeOf e1; let r2 := edgeOf e2
  (bitPos e0 (ι r0.1) (ι r0.2), bitPos e1 (ι r1.1) (ι r1.2), bitPos e2 (ι r2.1) (ι r2.2))

def pmActive (mask : Nat) (ι : Fin 6 → Fin 4) (p : Fin 15) : Bool :=
  let (b0, b1, b2) := pmBitPos ι p
  Nat.testBit mask b0 && Nat.testBit mask b1 && Nat.testBit mask b2

def pmAllForced (forced : Nat) (ι : Fin 6 → Fin 4) (p : Fin 15) : Bool :=
  let (b0, b1, b2) := pmBitPos ι p
  Nat.testBit forced b0 && Nat.testBit forced b1 && Nat.testBit forced b2

def pmHasEdge (p ei : Fin 15) : Bool :=
  let (e0, e1, e2) := pmEdges p
  decide (e0 = ei ∨ e1 = ei ∨ e2 = ei)

/-- Clear bit `b` in `n`. -/
def clearBit (n b : Nat) : Nat :=
  n ^^^ (if Nat.testBit n b then 1 <<< b else 0)

/-- Set bit `b` in `n`. -/
def setBit (n b : Nat) : Nat :=
  n ||| (1 <<< b)

lemma testBit_setBit (n b k : Nat) :
    Nat.testBit (setBit n b) k = (Nat.testBit n k || decide (k = b)) := by
  simp only [setBit, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
  by_cases h : k = b
  · subst h; simp
  · have h1 : decide (k = b) = false := decide_eq_false h
    rw [h1, Bool.or_false]
    by_cases hlt : b ≤ k
    · have hne : k - b ≠ 0 := by omega
      have : Nat.testBit 1 (k - b) = false := by
        cases hkb : k - b with
        | zero => exact absurd hkb hne
        | succ m => simp [Nat.testBit_succ]
      simp [hlt, this]
    · simp [hlt]

lemma testBit_clearBit (n b k : Nat) :
    Nat.testBit (clearBit n b) k = (Nat.testBit n k && decide (k ≠ b)) := by
  dsimp [clearBit]
  by_cases hb : Nat.testBit n b = true
  · rw [if_pos hb, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hk : k = b
    · subst hk; simp [hb]
    · have hne : decide (k ≠ b) = true := decide_eq_true hk
      rw [hne, Bool.and_true]
      by_cases hbk : b ≤ k
      · have hne' : k - b ≠ 0 := by omega
        cases hm : k - b with
        | zero => exact absurd hm hne'
        | succ m => simp [hbk, Nat.testBit_succ]
      · simp [hbk]
  · simp only [Bool.not_eq_true] at hb
    rw [if_neg (by simp [hb]), Nat.xor_zero]
    by_cases hk : k = b
    · subst hk; simp [hb]
    · simp [hk]

/-- The 4 refutation trace instructions. -/
inductive Step where
  | contraMono (c : Fin 4) : Step
  | forceMono (c : Fin 4) (ei : Fin 15) : Step
  | killNM (col : Nat) (p : Fin 15) (k : Fin 3) : Step
  | contraNM (col : Nat) (p : Fin 15) : Step
  deriving Repr, DecidableEq

def isMonoCol (col : Nat) : Bool :=
  let c0 := decodeCol col 0
  decide (decodeCol col 1 = c0 ∧ decodeCol col 2 = c0 ∧ decodeCol col 3 = c0 ∧
          decodeCol col 4 = c0 ∧ decodeCol col 5 = c0)

/-- Execute a refutation trace; returns `true` iff a sound contradiction is reached. -/
def checkTrace : Nat → Nat → List Step → Bool
  | _, _, [] => false
  | mask, forced, step :: rest =>
    match step with
    | Step.contraMono c =>
      -- All 15 PMs are inactive for monochromatic color c!
      (List.finRange 15).all (fun p => !pmActive mask (fun _ => c) p)
    | Step.forceMono c ei =>
      -- Every active PM for monochromatic color c contains edge ei!
      if (List.finRange 15).all (fun p => !pmActive mask (fun _ => c) p || pmHasEdge p ei) then
        checkTrace mask (setBit forced (bitPos ei c c)) rest
      else
        false
    | Step.contraNM col p =>
      let ι := decodeCol col
      !isMonoCol col &&
      pmAllForced forced ι p &&
      (List.finRange 15).all (fun q => decide (q = p) || !pmActive mask ι q)
    | Step.killNM col p k =>
      let ι := decodeCol col
      let (b0, b1, b2) := pmBitPos ι p
      let okNM := !isMonoCol col &&
        (List.finRange 15).all (fun q => decide (q = p) || !pmActive mask ι q)
      let okKill := match k with
        | ⟨0, _⟩ => Nat.testBit forced b1 && Nat.testBit forced b2
        | ⟨1, _⟩ => Nat.testBit forced b0 && Nat.testBit forced b2
        | ⟨2, _⟩ => Nat.testBit forced b0 && Nat.testBit forced b1
      let bKill := match k with
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
      if okNM && okKill then
        checkTrace (clearBit mask bKill) forced rest
      else
        false

lemma pmWeight_eq_zero_of_not_active {F : Type*} [CommRing F] (W : WeightsN 6 4 F)
    (mask forced : Nat) (hs : StateSound W mask forced)
    (ι : Fin 6 → Fin 4) (p : Fin 15) (h : pmActive mask ι p = false) :
    pmWeight W ι p = 0 := by
  dsimp [pmActive, pmBitPos] at h
  dsimp [pmWeight, edgeWeightAt]
  simp only [Bool.and_eq_false_iff] at h
  rcases h with (h0 | h1) | h2
  · rw [hs.1 (pmEdges p).1 _ _ h0, zero_mul]
  · rw [hs.1 (pmEdges p).2.1 _ _ h1, zero_mul, mul_zero]
  · rw [hs.1 (pmEdges p).2.2 _ _ h2, mul_zero, mul_zero]

lemma pmWeight_ne_zero_of_allForced {F : Type*} [Field F] (W : WeightsN 6 4 F)
    (mask forced : Nat) (hs : StateSound W mask forced)
    (ι : Fin 6 → Fin 4) (p : Fin 15) (h : pmAllForced forced ι p = true) :
    pmWeight W ι p ≠ 0 := by
  dsimp [pmAllForced, pmBitPos] at h
  dsimp [pmWeight, edgeWeightAt]
  simp only [Bool.and_eq_true] at h
  exact mul_ne_zero (hs.2 (pmEdges p).1 _ _ h.1.1)
    (mul_ne_zero (hs.2 (pmEdges p).2.1 _ _ h.1.2) (hs.2 (pmEdges p).2.2 _ _ h.2))

lemma not_allEqual_of_not_isMonoCol (col : Nat) (h : isMonoCol col = false) :
    ¬ allEqual (decodeCol col) := by
  intro hall
  dsimp [isMonoCol] at h
  have h1 : decodeCol col 1 = decodeCol col 0 := hall 1 0
  have h2 : decodeCol col 2 = decodeCol col 0 := hall 2 0
  have h3 : decodeCol col 3 = decodeCol col 0 := hall 3 0
  have h4 : decodeCol col 4 = decodeCol col 0 := hall 4 0
  have h5 : decodeCol col 5 = decodeCol col 0 := hall 5 0
  simp [h1, h2, h3, h4, h5] at h

/-- Soundness of `checkTrace`: if `checkTrace mask forced tr = true` on a sound state for `W`,
    then `EqSystemN 6 4 W` is impossible! -/
theorem checkTrace_sound {F : Type*} [Field F] (W : WeightsN 6 4 F)
    (hW : EqSystemN 6 4 W) :
    ∀ (tr : List Step) (mask forced : Nat),
      StateSound W mask forced →
      checkTrace mask forced tr = true →
      False := by
  intro tr
  induction tr with
  | nil => intro _ _ _ h; simp [checkTrace] at h
  | cons step rest ih =>
    intro mask forced hs hchk
    cases step with
    | contraMono c =>
      simp only [checkTrace, List.all_eq_true, Bool.not_eq_true'] at hchk
      have h1 : pmSumN 6 4 W (fun _ => c) = 1 := by
        rw [hW (fun _ => c)]; simp [allEqual]
      rw [pmSumN_6_eq_sum15] at h1
      have h0 : ∑ p : Fin 15, pmWeight W (fun _ => c) p = 0 := by
        apply Finset.sum_eq_zero; intro p _
        exact pmWeight_eq_zero_of_not_active W mask forced hs (fun _ => c) p (hchk p (List.mem_finRange p))
      rw [h0] at h1
      exact zero_ne_one h1
    | forceMono c ei =>
      simp only [checkTrace] at hchk
      split at hchk
      · rename_i hall
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
        have hnz : W (mkEdge (edgeOf ei).1 (edgeOf ei).2 c c) ≠ 0 := by
          intro hzero
          have h1 : pmSumN 6 4 W (fun _ => c) = 1 := by
            rw [hW (fun _ => c)]; simp [allEqual]
          rw [pmSumN_6_eq_sum15] at h1
          have h0 : ∑ p : Fin 15, pmWeight W (fun _ => c) p = 0 := by
            apply Finset.sum_eq_zero; intro p _
            rcases hall p (List.mem_finRange p) with hna | hhas
            · exact pmWeight_eq_zero_of_not_active W mask forced hs (fun _ => c) p hna
            · dsimp [pmHasEdge] at hhas
              dsimp [pmWeight, edgeWeightAt]
              rcases hpm : pmEdges p with ⟨e0, e1, e2⟩
              rw [hpm] at hhas
              simp only [decide_eq_true_eq] at hhas
              rcases hhas with rfl | rfl | rfl
              · rw [hzero, zero_mul]
              · rw [hzero, zero_mul, mul_zero]
              · rw [hzero, mul_zero, mul_zero]
          rw [h0] at h1
          exact zero_ne_one h1
        have hs' : StateSound W mask (setBit forced (bitPos ei c c)) := by
          refine ⟨hs.1, ?_⟩
          intro ej a b htb
          rw [testBit_setBit] at htb
          simp only [Bool.or_eq_true, decide_eq_true_eq] at htb
          rcases htb with hold | heq
          · exact hs.2 ej a b hold
          · dsimp [bitPos] at heq
            have hej : ej = ei := Fin.ext (by omega)
            have ha : a = c := Fin.ext (by omega)
            have hb : b = c := Fin.ext (by omega)
            subst hej ha hb; exact hnz
        exact ih mask (setBit forced (bitPos ei c c)) hs' hchk
      · exact Bool.noConfusion hchk
    | contraNM col p =>
      simp only [checkTrace, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hnm, hfor⟩, hother⟩
      have h0 : pmSumN 6 4 W (decodeCol col) = 0 := by
        rw [hW (decodeCol col), if_neg (not_allEqual_of_not_isMonoCol col hnm)]
      rw [pmSumN_6_eq_sum15] at h0
      have hsum : ∑ q : Fin 15, pmWeight W (decodeCol col) q = pmWeight W (decodeCol col) p := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        have hrest : ∑ q ∈ Finset.univ.erase p, pmWeight W (decodeCol col) q = 0 := by
          apply Finset.sum_eq_zero; intro q hq
          have hqp : q ≠ p := Finset.ne_of_mem_erase hq
          have hna : pmActive mask (decodeCol col) q = false :=
            (hother q (List.mem_finRange q)).resolve_left hqp
          exact pmWeight_eq_zero_of_not_active W mask forced hs (decodeCol col) q hna
        rw [hrest, add_zero]
      rw [hsum] at h0
      exact pmWeight_ne_zero_of_allForced W mask forced hs (decodeCol col) p hfor h0
    | killNM col p k =>
      simp only [checkTrace] at hchk
      split_ifs at hchk with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hnm, hother⟩, hkill⟩
        have h0 : pmSumN 6 4 W (decodeCol col) = 0 := by
          rw [hW (decodeCol col), if_neg (not_allEqual_of_not_isMonoCol col hnm)]
        rw [pmSumN_6_eq_sum15] at h0
        have hsum : ∑ q : Fin 15, pmWeight W (decodeCol col) q = pmWeight W (decodeCol col) p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          have hrest : ∑ q ∈ Finset.univ.erase p, pmWeight W (decodeCol col) q = 0 := by
            apply Finset.sum_eq_zero; intro q hq
            have hqp : q ≠ p := Finset.ne_of_mem_erase hq
            have hna : pmActive mask (decodeCol col) q = false :=
              (hother q (List.mem_finRange q)).resolve_left hqp
            exact pmWeight_eq_zero_of_not_active W mask forced hs (decodeCol col) q hna
          rw [hrest, add_zero]
        rw [hsum] at h0
        dsimp [pmWeight, edgeWeightAt] at h0
        rcases hpm : pmEdges p with ⟨e0, e1, e2⟩
        rw [hpm] at h0
        dsimp only at h0
        -- Extract which of the 3 edge weights of p must be zero!
        let ι := decodeCol col
        fin_cases k
        · simp only [Bool.and_eq_true] at hkill
          have h1 : W (mkEdge (edgeOf e1).1 (edgeOf e1).2 (ι (edgeOf e1).1) (ι (edgeOf e1).2)) ≠ 0 := by
            have := hkill.1; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e1 _ _ this
          have h2 : W (mkEdge (edgeOf e2).1 (edgeOf e2).2 (ι (edgeOf e2).1) (ι (edgeOf e2).2)) ≠ 0 := by
            have := hkill.2; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e2 _ _ this
          have h0z : W (mkEdge (edgeOf e0).1 (edgeOf e0).2 (ι (edgeOf e0).1) (ι (edgeOf e0).2)) = 0 :=
            (mul_eq_zero.mp h0).resolve_right (mul_ne_zero h1 h2)
          have hs' : StateSound W (clearBit mask (pmBitPos ι p).1) forced := by
            refine ⟨?_, hs.2⟩
            intro ej a b htb
            rw [testBit_clearBit] at htb
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at htb
            rcases htb with hold | heq
            · exact hs.1 ej a b hold
            · dsimp [pmBitPos, bitPos] at heq; rw [hpm] at heq; dsimp only at heq
              have hej : ej = e0 := Fin.ext (by omega)
              have ha : a = ι (edgeOf e0).1 := Fin.ext (by omega)
              have hb : b = ι (edgeOf e0).2 := Fin.ext (by omega)
              subst hej ha hb; exact h0z
          exact ih (clearBit mask (pmBitPos ι p).1) forced hs' hchk
        · simp only [Bool.and_eq_true] at hkill
          have h0n : W (mkEdge (edgeOf e0).1 (edgeOf e0).2 (ι (edgeOf e0).1) (ι (edgeOf e0).2)) ≠ 0 := by
            have := hkill.1; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e0 _ _ this
          have h2n : W (mkEdge (edgeOf e2).1 (edgeOf e2).2 (ι (edgeOf e2).1) (ι (edgeOf e2).2)) ≠ 0 := by
            have := hkill.2; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e2 _ _ this
          have h1z : W (mkEdge (edgeOf e1).1 (edgeOf e1).2 (ι (edgeOf e1).1) (ι (edgeOf e1).2)) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h0n)).resolve_right h2n
          have hs' : StateSound W (clearBit mask (pmBitPos ι p).2.1) forced := by
            refine ⟨?_, hs.2⟩
            intro ej a b htb
            rw [testBit_clearBit] at htb
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at htb
            rcases htb with hold | heq
            · exact hs.1 ej a b hold
            · dsimp [pmBitPos, bitPos] at heq; rw [hpm] at heq; dsimp only at heq
              have hej : ej = e1 := Fin.ext (by omega)
              have ha : a = ι (edgeOf e1).1 := Fin.ext (by omega)
              have hb : b = ι (edgeOf e1).2 := Fin.ext (by omega)
              subst hej ha hb; exact h1z
          exact ih (clearBit mask (pmBitPos ι p).2.1) forced hs' hchk
        · simp only [Bool.and_eq_true] at hkill
          have h0n : W (mkEdge (edgeOf e0).1 (edgeOf e0).2 (ι (edgeOf e0).1) (ι (edgeOf e0).2)) ≠ 0 := by
            have := hkill.1; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e0 _ _ this
          have h1n : W (mkEdge (edgeOf e1).1 (edgeOf e1).2 (ι (edgeOf e1).1) (ι (edgeOf e1).2)) ≠ 0 := by
            have := hkill.2; dsimp [pmBitPos] at this; rw [hpm] at this; exact hs.2 e1 _ _ this
          have h2z : W (mkEdge (edgeOf e2).1 (edgeOf e2).2 (ι (edgeOf e2).1) (ι (edgeOf e2).2)) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h0n)).resolve_left h1n
          have hs' : StateSound W (clearBit mask (pmBitPos ι p).2.2) forced := by
            refine ⟨?_, hs.2⟩
            intro ej a b htb
            rw [testBit_clearBit] at htb
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at htb
            rcases htb with hold | heq
            · exact hs.1 ej a b hold
            · dsimp [pmBitPos, bitPos] at heq; rw [hpm] at heq; dsimp only at heq
              have hej : ej = e2 := Fin.ext (by omega)
              have ha : a = ι (edgeOf e2).1 := Fin.ext (by omega)
              have hb : b = ι (edgeOf e2).2 := Fin.ext (by omega)
              subst hej ha hb; exact h2z
          exact ih (clearBit mask (pmBitPos ι p).2.2) forced hs' hchk

/-! ## Section 4: Pure-Core Extraction (Case 1: every vertex has `|S_act| = 2 ∨ W(u, w) = 0`) -/

/-- Build initial 240-bit `(mask, forced)` from `S : Fin 6 → Fin 6` (6 pairs) and 4 pure-edge 15-bit masks `M : Fin 4 → Nat`. -/
def initMaskBit (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) (ei : Fin 15) (a b : Fin 4) : Bool :=
  if Nat.testBit (M 0) ei.1 then decide (a = 0 ∧ b = 0)
  else if Nat.testBit (M 1) ei.1 then decide (a = 1 ∧ b = 1)
  else if Nat.testBit (M 2) ei.1 then decide (a = 2 ∧ b = 2)
  else if Nat.testBit (M 3) ei.1 then decide (a = 3 ∧ b = 3)
  else
    let rs := edgeOf ei
    inPair (S rs.1) a && inPair (S rs.2) b

def initForcedBit (M : Fin 4 → Nat) (ei : Fin 15) (a b : Fin 4) : Bool :=
  (Nat.testBit (M 0) ei.1 && decide (a = 0 ∧ b = 0)) ||
  (Nat.testBit (M 1) ei.1 && decide (a = 1 ∧ b = 1)) ||
  (Nat.testBit (M 2) ei.1 && decide (a = 2 ∧ b = 2)) ||
  (Nat.testBit (M 3) ei.1 && decide (a = 3 ∧ b = 3))

def packBits (f : Fin 15 → Fin 4 → Fin 4 → Bool) : Nat :=
  (List.finRange 15).foldl (fun acc ei =>
    (List.finRange 4).foldl (fun acc2 a =>
      (List.finRange 4).foldl (fun acc3 b =>
        if f ei a b then setBit acc3 (bitPos ei a b) else acc3) acc2) acc) 0

def initMask (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) : Nat :=
  packBits (initMaskBit S M)

def initForced (M : Fin 4 → Nat) : Nat :=
  packBits (initForcedBit M)

lemma testBit_packBits (f : Fin 15 → Fin 4 → Fin 4 → Bool) (ei : Fin 15) (a b : Fin 4) :
    Nat.testBit (packBits f) (bitPos ei a b) = f ei a b := by
  have hinner : ∀ (L : List (Fin 4)) (h : Fin 4 → Nat) (p : Fin 4 → Bool) (init : Nat) (k : Nat),
      Nat.testBit (L.foldl (fun acc x => if p x then setBit acc (h x) else acc) init) k =
      (Nat.testBit init k || L.any (fun x => p x && decide (k = h x))) := by
    intro L h p
    induction L with
    | nil => intro init k; simp
    | cons x xs ih =>
      intro init k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      by_cases hpx : p x = true
      · rw [if_pos hpx, testBit_setBit]; simp [hpx, Bool.or_assoc]
      · simp only [Bool.not_eq_true] at hpx
        rw [if_neg (by simp [hpx])]; simp [hpx]
  have hmid : ∀ (L : List (Fin 4)) (g : Fin 4 → Fin 4 → Nat) (q : Fin 4 → Fin 4 → Bool) (init : Nat) (k : Nat),
      Nat.testBit (L.foldl (fun acc a =>
        (List.finRange 4).foldl (fun acc2 b => if q a b then setBit acc2 (g a b) else acc2) acc) init) k =
      (Nat.testBit init k || L.any (fun a => (List.finRange 4).any (fun b => q a b && decide (k = g a b)))) := by
    intro L g q
    induction L with
    | nil => intro init k; simp
    | cons x xs ih =>
      intro init k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner]; simp [Bool.or_assoc]
  have houter : ∀ (L : List (Fin 15)) (init : Nat) (k : Nat),
      Nat.testBit (L.foldl (fun acc e =>
        (List.finRange 4).foldl (fun acc2 a =>
          (List.finRange 4).foldl (fun acc3 b =>
            if f e a b then setBit acc3 (bitPos e a b) else acc3) acc2) acc) init) k =
      (Nat.testBit init k || L.any (fun e => (List.finRange 4).any (fun a =>
        (List.finRange 4).any (fun b => f e a b && decide (k = bitPos e a b))))) := by
    intro L
    induction L with
    | nil => intro init k; simp
    | cons x xs ih =>
      intro init k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hmid]; simp [Bool.or_assoc]
  dsimp [packBits]
  rw [houter, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e', _, a', _, b', _, hf, hbp⟩
    dsimp [bitPos] at hbp
    have he : e' = ei := Fin.ext (by omega)
    have ha : a' = a := Fin.ext (by omega)
    have hb : b' = b := Fin.ext (by omega)
    subst he ha hb; exact hf
  · intro hf
    exact ⟨ei, List.mem_finRange _, a, List.mem_finRange _, b, List.mem_finRange _, hf, rfl⟩

/-- Extract the 15-bit matching mask of edges in PM `p` that touch at least one vertex `u` with `c ∉ S u`. -/
def matchingOfPM (S : Fin 6 → Fin 6) (c : Fin 4) (p : Fin 15) : Nat :=
  let (e0, e1, e2) := pmEdges p
  let touches (ei : Fin 15) : Bool :=
    let rs := edgeOf ei
    !inPair (S rs.1) c || !inPair (S rs.2) c
  (if touches e0 then 1 <<< e0.1 else 0) |||
  (if touches e1 then 1 <<< e1.1 else 0) |||
  (if touches e2 then 1 <<< e2.1 else 0)

lemma edgeOf_ne (ei : Fin 15) : (edgeOf ei).1 ≠ (edgeOf ei).2 := by
  revert ei; decide

lemma testBit_matchingOfPM (S : Fin 6 → Fin 6) (c : Fin 4) (p ei : Fin 15) :
    Nat.testBit (matchingOfPM S c p) ei.1 =
      (pmHasEdge p ei && (!inPair (S (edgeOf ei).1) c || !inPair (S (edgeOf ei).2) c)) := by
  dsimp [matchingOfPM, pmHasEdge]
  rcases hpm : pmEdges p with ⟨e0, e1, e2⟩
  have hbit : ∀ (e : Fin 15) (b : Bool),
      Nat.testBit (if b then 1 <<< e.1 else 0) ei.1 = (b && decide (e = ei)) := by
    intro e b
    cases b with
    | false => simp
    | true =>
      simp only [ite_true, Bool.true_and, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases h : e = ei
      · subst h; simp
      · have hne : e.1 ≠ ei.1 := fun heq => h (Fin.ext heq)
        rw [decide_eq_false h]
        by_cases hle : e.1 ≤ ei.1
        · have hpos : ei.1 - e.1 ≠ 0 := by omega
          cases hm : ei.1 - e.1 with
          | zero => exact absurd hm hpos
          | succ m => simp [hle, Nat.testBit_succ]
        · simp [hle]
  have hne : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
    have hall : ∀ (q : Fin 15), (pmEdges q).1 ≠ (pmEdges q).2.1 ∧
        (pmEdges q).1 ≠ (pmEdges q).2.2 ∧ (pmEdges q).2.1 ≠ (pmEdges q).2.2 := by decide
    have hq := hall p; rw [hpm] at hq; exact hq
  simp only [Nat.testBit_or, hbit]
  by_cases h0 : e0 = ei
  · have h1 : e1 ≠ ei := fun h => hne.1 (h0.trans h.symm)
    have h2 : e2 ≠ ei := fun h => hne.2.1 (h0.trans h.symm)
    simp [h0, h1, h2]
  · by_cases h1 : e1 = ei
    · have h2 : e2 ≠ ei := fun h => hne.2.2 (h1.trans h.symm)
      simp [h0, h1, h2]
    · by_cases h2 : e2 = ei
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]

lemma pmWeight_ne_zero_imp_edge {F : Type*} [Field F] (W : WeightsN 6 4 F)
    (ι : Fin 6 → Fin 4) (p ei : Fin 15) (hp : pmWeight W ι p ≠ 0) (he : pmHasEdge p ei = true) :
    edgeWeightAt W ι ei ≠ 0 := by
  dsimp [pmHasEdge] at he
  dsimp [pmWeight] at hp
  rcases hpm : pmEdges p with ⟨e0, e1, e2⟩
  rw [hpm] at he hp
  dsimp only at hp
  simp only [decide_eq_true_eq] at he
  rcases he with rfl | rfl | rfl
  · exact left_ne_zero_of_mul hp
  · exact left_ne_zero_of_mul (right_ne_zero_of_mul hp)
  · exact right_ne_zero_of_mul (right_ne_zero_of_mul hp)

/-- **Pure-Core Soundness Theorem (Case 1)**:
    If `W` satisfies `EqSystemN 6 4 W` and has Pure-Core structure `S : Fin 6 → Fin 6`
    (meaning at every vertex `u`, every `c ∉ S u` has a unique pure locked neighbor `v_c(u)`
    and no other edge at `u` has color `c` at `u`, while every non-pure edge vanishes outside `S u`),
    then there exist 4 active monochromatic PMs `P : Fin 4 → Fin 15` such that
    `M c = matchingOfPM S c (P c)` are pairwise disjoint and
    `StateSound W (initMask S M) (initForced M)` holds! -/
theorem pureCore_stateSound {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (S : Fin 6 → Fin 6) (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (S u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    ∃ P : Fin 4 → Fin 15,
      let M : Fin 4 → Nat := fun c => matchingOfPM S c (P c)
      (∀ c1 c2 : Fin 4, c1 ≠ c2 → (M c1 &&& M c2) = 0) ∧
      StateSound W (initMask S M) (initForced M) := by
  -- For each color c : Fin 4, pick an active monochromatic PM P c!
  have hexP : ∀ c : Fin 4, ∃ p : Fin 15, pmWeight W (fun _ => c) p ≠ 0 := by
    intro c
    have h1 : pmSumN 6 4 W (fun _ => c) = 1 := by
      rw [hW (fun _ => c)]; simp [allEqual]
    rw [pmSumN_6_eq_sum15] at h1
    by_contra hall
    push Not at hall
    have h0 : ∑ p : Fin 15, pmWeight W (fun _ => c) p = 0 :=
      Finset.sum_eq_zero (fun p _ => hall p)
    rw [h0] at h1; exact zero_ne_one h1
  choose P hP using hexP
  refine ⟨P, ?_, ?_⟩
  · -- Key property: every edge ei with testBit (M c) ei.1 = true is strictly PURE of color c!
    have hM_pure : ∀ (c : Fin 4) (ei : Fin 15),
        Nat.testBit (matchingOfPM S c (P c)) ei.1 = true →
        W (mkEdge (edgeOf ei).1 (edgeOf ei).2 c c) ≠ 0 ∧
        ∀ a b : Fin 4, (a, b) ≠ (c, c) → W (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) = 0 := by
      intro c ei htb
      rw [testBit_matchingOfPM] at htb
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at htb
      rcases htb with ⟨hhas, hr | hs⟩
      · have hnz := pmWeight_ne_zero_imp_edge W (fun _ => c) (P c) ei (hP c) hhas
        dsimp [edgeWeightAt] at hnz
        have hspec := hpure (edgeOf ei).1 c hr
        have heq : (edgeOf ei).2 = v_of (edgeOf ei).1 c := by
          by_contra hne
          exact hnz (hspec.2.2.2 (edgeOf ei).2 (edgeOf_ne ei).symm hne c)
        rw [heq]; exact ⟨hspec.2.1, hspec.2.2.1⟩
      · have hnz := pmWeight_ne_zero_imp_edge W (fun _ => c) (P c) ei (hP c) hhas
        dsimp [edgeWeightAt] at hnz
        rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei)] at hnz
        have hspec := hpure (edgeOf ei).2 c hs
        have heq : (edgeOf ei).1 = v_of (edgeOf ei).2 c := by
          by_contra hne
          exact hnz (hspec.2.2.2 (edgeOf ei).1 (edgeOf_ne ei) hne c)
        refine ⟨by rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei), heq]; exact hspec.2.1, fun a b hab => ?_⟩
        rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei), heq]
        exact hspec.2.2.1 b a (fun h => hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    -- Therefore M c1 and M c2 are pairwise disjoint for c1 ≠ c2!
    intro c1 c2 h12
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 15
    · let ei : Fin 15 := ⟨i, hi⟩
      by_cases h1 : Nat.testBit (matchingOfPM S c1 (P c1)) i = true
      · by_cases h2 : Nat.testBit (matchingOfPM S c2 (P c2)) i = true
        · have hp1 := hM_pure c1 ei h1
          have hp2 := hM_pure c2 ei h2
          have h0 := hp1.2 c2 c2 (fun h => h12 (congrArg Prod.fst h).symm)
          exact absurd h0 hp2.1
        · simp [h2]
      · simp [h1]
    · -- Any bit ≥ 15 in matchingOfPM is false!
      have hlt : matchingOfPM S c1 (P c1) < 2 ^ 15 := by
        dsimp [matchingOfPM]
        rcases pmEdges (P c1) with ⟨e0, e1, e2⟩
        have hb : ∀ (e : Fin 15) (b : Bool), (if b then 1 <<< e.1 else 0) < 2 ^ 15 := by
          intro e b; cases b <;> simp [Nat.shiftLeft_eq]
          exact Nat.pow_lt_pow_right (by omega : 1 < 2) e.2
        exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb e0 _) (hb e1 _)) (hb e2 _)
      have h15i : 15 ≤ i := by omega
      have hpow : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) h15i
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)]
      simp
  · -- Prove StateSound W (initMask S M) (initForced M)!
    -- Reuse the exact same hM_pure helper!
    have hM_pure : ∀ (c : Fin 4) (ei : Fin 15),
        Nat.testBit (matchingOfPM S c (P c)) ei.1 = true →
        W (mkEdge (edgeOf ei).1 (edgeOf ei).2 c c) ≠ 0 ∧
        ∀ a b : Fin 4, (a, b) ≠ (c, c) → W (mkEdge (edgeOf ei).1 (edgeOf ei).2 a b) = 0 := by
      intro c ei htb
      rw [testBit_matchingOfPM] at htb
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at htb
      rcases htb with ⟨hhas, hr | hs⟩
      · have hnz := pmWeight_ne_zero_imp_edge W (fun _ => c) (P c) ei (hP c) hhas
        dsimp [edgeWeightAt] at hnz
        have hspec := hpure (edgeOf ei).1 c hr
        have heq : (edgeOf ei).2 = v_of (edgeOf ei).1 c := by
          by_contra hne
          exact hnz (hspec.2.2.2 (edgeOf ei).2 (edgeOf_ne ei).symm hne c)
        rw [heq]; exact ⟨hspec.2.1, hspec.2.2.1⟩
      · have hnz := pmWeight_ne_zero_imp_edge W (fun _ => c) (P c) ei (hP c) hhas
        dsimp [edgeWeightAt] at hnz
        rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei)] at hnz
        have hspec := hpure (edgeOf ei).2 c hs
        have heq : (edgeOf ei).1 = v_of (edgeOf ei).2 c := by
          by_contra hne
          exact hnz (hspec.2.2.2 (edgeOf ei).1 (edgeOf_ne ei) hne c)
        refine ⟨by rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei), heq]; exact hspec.2.1, fun a b hab => ?_⟩
        rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei), heq]
        exact hspec.2.2.1 b a (fun h => hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
    constructor
    · -- mask bit = false → W = 0
      intro ei a b htb
      dsimp [initMask] at htb
      rw [testBit_packBits] at htb
      dsimp [initMaskBit] at htb
      split at htb
      · rename_i h0; simp only [decide_eq_false_iff_not] at htb
        exact (hM_pure 0 ei h0).2 a b (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      · split at htb
        · rename_i h1; simp only [decide_eq_false_iff_not] at htb
          exact (hM_pure 1 ei h1).2 a b (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
        · split at htb
          · rename_i h2; simp only [decide_eq_false_iff_not] at htb
            exact (hM_pure 2 ei h2).2 a b (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
          · split at htb
            · rename_i h3; simp only [decide_eq_false_iff_not] at htb
              exact (hM_pure 3 ei h3).2 a b (fun h => htb ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
            · -- Not in any M c, and either inPair (S r) a = false or inPair (S s) b = false!
              rename_i h0 h1 h2 h3
              simp only [Bool.and_eq_false_iff] at htb
              have hnotM : ∀ c : Fin 4, Nat.testBit (matchingOfPM S c (P c)) ei.1 = false := by
                intro c; fin_cases c
                · exact Bool.eq_false_iff.mpr h0
                · exact Bool.eq_false_iff.mpr h1
                · exact Bool.eq_false_iff.mpr h2
                · exact Bool.eq_false_iff.mpr h3
              rcases htb with ha_out | hb_out
              · -- a ∉ S (edgeOf ei).1! Since ei ∉ M a, (edgeOf ei).2 ≠ v_of (edgeOf ei).1 a!
                have hspec := hpure (edgeOf ei).1 a ha_out
                have hne_v : (edgeOf ei).2 ≠ v_of (edgeOf ei).1 a := by
                  intro heq
                  -- If (edgeOf ei).2 = v_of r a, then ei MUST be in P a (since r can only match v_of r a in color a)!
                  -- Wait: check! In P a, there is an edge ej incident to r; since W(r, x, a, a) = 0 for x ≠ v_of r a,
                  -- ej MUST be ei, contradicting hnotM a!
                  have hcov : ∃ ej : Fin 15, pmHasEdge (P a) ej = true ∧
                      ((edgeOf ej).1 = (edgeOf ei).1 ∨ (edgeOf ej).2 = (edgeOf ei).1) := by
                    have : ∀ (p : Fin 15) (u : Fin 6), ∃ ej : Fin 15, pmHasEdge p ej = true ∧
                        ((edgeOf ej).1 = u ∨ (edgeOf ej).2 = u) := by decide
                    exact this (P a) (edgeOf ei).1
                  rcases hcov with ⟨ej, hej_in, hej_inc⟩
                  have hnz := pmWeight_ne_zero_imp_edge W (fun _ => a) (P a) ej (hP a) hej_in
                  dsimp [edgeWeightAt] at hnz
                  have hej_eq : ej = ei := by
                    have hother : (edgeOf ej = ((edgeOf ei).1, (edgeOf ei).2) ∨
                        edgeOf ej = ((edgeOf ei).2, (edgeOf ei).1)) := by
                      rcases hej_inc with h1 | h2
                      · have h2v : (edgeOf ej).2 = v_of (edgeOf ei).1 a := by
                          by_contra hne
                          rw [h1] at hnz
                          exact hnz (hspec.2.2.2 (edgeOf ej).2 (h1 ▸ (edgeOf_ne ej).symm) hne a)
                        left; exact Prod.ext h1 (h2v.trans heq.symm)
                      · have h1v : (edgeOf ej).1 = v_of (edgeOf ei).1 a := by
                          by_contra hne
                          rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ej), h2] at hnz
                          exact hnz (hspec.2.2.2 (edgeOf ej).1 (h2 ▸ edgeOf_ne ej) hne a)
                        right; exact Prod.ext (h1v.trans heq.symm) h2
                    have hinj : ∀ e1 e2 : Fin 15,
                        (edgeOf e1 = (edgeOf e2) ∨ edgeOf e1 = ((edgeOf e2).2, (edgeOf e2).1)) → e1 = e2 := by decide
                    exact hinj ej ei hother
                  subst hej_eq
                  have hm := hnotM a
                  rw [testBit_matchingOfPM, hej_in, ha_out] at hm
                  simp at hm
                exact hspec.2.2.2 (edgeOf ei).2 (edgeOf_ne ei).symm hne_v b
              · -- b ∉ S (edgeOf ei).2! Symmetric!
                have hspec := hpure (edgeOf ei).2 b hb_out
                have hne_v : (edgeOf ei).1 ≠ v_of (edgeOf ei).2 b := by
                  intro heq
                  have hcov : ∃ ej : Fin 15, pmHasEdge (P b) ej = true ∧
                      ((edgeOf ej).1 = (edgeOf ei).2 ∨ (edgeOf ej).2 = (edgeOf ei).2) := by
                    have : ∀ (p : Fin 15) (u : Fin 6), ∃ ej : Fin 15, pmHasEdge p ej = true ∧
                        ((edgeOf ej).1 = u ∨ (edgeOf ej).2 = u) := by decide
                    exact this (P b) (edgeOf ei).2
                  rcases hcov with ⟨ej, hej_in, hej_inc⟩
                  have hnz := pmWeight_ne_zero_imp_edge W (fun _ => b) (P b) ej (hP b) hej_in
                  dsimp [edgeWeightAt] at hnz
                  have hej_eq : ej = ei := by
                    have hother : (edgeOf ej = ((edgeOf ei).1, (edgeOf ei).2) ∨
                        edgeOf ej = ((edgeOf ei).2, (edgeOf ei).1)) := by
                      rcases hej_inc with h1 | h2
                      · have h2v : (edgeOf ej).2 = v_of (edgeOf ei).2 b := by
                          by_contra hne
                          rw [h1] at hnz
                          exact hnz (hspec.2.2.2 (edgeOf ej).2 (h1 ▸ (edgeOf_ne ej).symm) hne b)
                        right; exact Prod.ext h1 (h2v.trans heq.symm)
                      · have h1v : (edgeOf ej).1 = v_of (edgeOf ei).2 b := by
                          by_contra hne
                          rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ej), h2] at hnz
                          exact hnz (hspec.2.2.2 (edgeOf ej).1 (h2 ▸ edgeOf_ne ej) hne b)
                        left; exact Prod.ext (h1v.trans heq.symm) h2
                    have hinj : ∀ e1 e2 : Fin 15,
                        (edgeOf e1 = (edgeOf e2) ∨ edgeOf e1 = ((edgeOf e2).2, (edgeOf e2).1)) → e1 = e2 := by decide
                    exact hinj ej ei hother
                  subst hej_eq
                  have hm := hnotM b
                  rw [testBit_matchingOfPM, hej_in, hb_out] at hm
                  simp at hm
                rw [KrennGu.mkEdge_symm _ _ _ _ (edgeOf_ne ei)]
                exact hspec.2.2.2 (edgeOf ei).1 (edgeOf_ne ei) hne_v a
    · -- forced bit = true → W ≠ 0
      intro ei a b htb
      dsimp [initForced] at htb
      rw [testBit_packBits] at htb
      dsimp [initForcedBit] at htb
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htb
      rcases htb with ((⟨h0, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩) | ⟨h2, rfl, rfl⟩) | ⟨h3, rfl, rfl⟩
      · exact (hM_pure 0 ei h0).1
      · exact (hM_pure 1 ei h1).1
      · exact (hM_pure 2 ei h2).1
      · exact (hM_pure 3 ei h3).1


/-! ## Section 5: Ultra-Fast 15-Op `fastInitMask` & `fastInitForced` (30x Kernel Speedup) -/

def pairBits : Fin 6 → Nat
  | ⟨0, _⟩ => 3   -- {0, 1}
  | ⟨1, _⟩ => 5   -- {0, 2}
  | ⟨2, _⟩ => 9   -- {0, 3}
  | ⟨3, _⟩ => 6   -- {1, 2}
  | ⟨4, _⟩ => 10  -- {1, 3}
  | ⟨5, _⟩ => 12  -- {2, 3}

def pairMask16 (p q : Fin 6) : Nat :=
  let bq := pairBits q
  let bp := pairBits p
  (if Nat.testBit bp 0 then bq else 0) |||
  (if Nat.testBit bp 1 then bq <<< 4 else 0) |||
  (if Nat.testBit bp 2 then bq <<< 8 else 0) |||
  (if Nat.testBit bp 3 then bq <<< 12 else 0)

def edgeMask16 (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) (ei : Fin 15) : Nat :=
  if Nat.testBit (M 0) ei.1 then 1
  else if Nat.testBit (M 1) ei.1 then 32
  else if Nat.testBit (M 2) ei.1 then 1024
  else if Nat.testBit (M 3) ei.1 then 32768
  else pairMask16 (S (edgeOf ei).1) (S (edgeOf ei).2)

def edgeForced16 (M : Fin 4 → Nat) (ei : Fin 15) : Nat :=
  (if Nat.testBit (M 0) ei.1 then 1 else 0) |||
  (if Nat.testBit (M 1) ei.1 then 32 else 0) |||
  (if Nat.testBit (M 2) ei.1 then 1024 else 0) |||
  (if Nat.testBit (M 3) ei.1 then 32768 else 0)

def pack15 (g : Fin 15 → Nat) : Nat :=
  (g 0) ||| (g 1 <<< 16) ||| (g 2 <<< 32) ||| (g 3 <<< 48) ||| (g 4 <<< 64) |||
  (g 5 <<< 80) ||| (g 6 <<< 96) ||| (g 7 <<< 112) ||| (g 8 <<< 128) ||| (g 9 <<< 144) |||
  (g 10 <<< 160) ||| (g 11 <<< 176) ||| (g 12 <<< 192) ||| (g 13 <<< 208) ||| (g 14 <<< 224)

def fastInitMask (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) : Nat :=
  pack15 (edgeMask16 S M)

def fastInitForced (M : Fin 4 → Nat) : Nat :=
  pack15 (edgeForced16 M)

lemma testBit_pairMask16 (p q : Fin 6) (a b : Fin 4) :
    Nat.testBit (pairMask16 p q) (a.1 * 4 + b.1) = (inPair p a && inPair q b) := by
  revert p q a b; decide

lemma pairMask16_lt (p q : Fin 6) : pairMask16 p q < 2 ^ 16 := by
  revert p q; decide

lemma edgeMask16_lt (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) (ei : Fin 15) :
    edgeMask16 S M ei < 2 ^ 16 := by
  dsimp [edgeMask16]
  split_ifs
  · omega
  · omega
  · omega
  · omega
  · exact pairMask16_lt _ _

lemma edgeForced16_lt (M : Fin 4 → Nat) (ei : Fin 15) :
    edgeForced16 M ei < 2 ^ 16 := by
  dsimp [edgeForced16]
  have h0 : (if Nat.testBit (M 0) ei.1 then 1 else 0) < 2 ^ 16 := by split_ifs <;> omega
  have h1 : (if Nat.testBit (M 1) ei.1 then 32 else 0) < 2 ^ 16 := by split_ifs <;> omega
  have h2 : (if Nat.testBit (M 2) ei.1 then 1024 else 0) < 2 ^ 16 := by split_ifs <;> omega
  have h3 : (if Nat.testBit (M 3) ei.1 then 32768 else 0) < 2 ^ 16 := by split_ifs <;> omega
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3

lemma testBit_shift16_eq (x : Nat) (hx : x < 2 ^ 16) (j ei : Fin 15) (k : Nat) (hk : k < 16) :
    Nat.testBit (x <<< (j.1 * 16)) (ei.1 * 16 + k) =
      if j = ei then Nat.testBit x k else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hj : j = ei
  · subst hj
    simp only [le_add_iff_nonneg_right, zero_le, decide_true, Bool.true_and, add_tsub_cancel_left, ↓reduceIte]
  · rw [if_neg hj]
    by_cases hle : j.1 * 16 ≤ ei.1 * 16 + k
    · have hlt : j.1 < ei.1 := by
        have hne : j.1 ≠ ei.1 := fun h => hj (Fin.ext h)
        omega
      have hge16 : 16 ≤ ei.1 * 16 + k - j.1 * 16 := by omega
      have hpow : 2 ^ 16 ≤ 2 ^ (ei.1 * 16 + k - j.1 * 16) := Nat.pow_le_pow_right (by omega : 0 < 2) hge16
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)]
      simp
    · simp [hle]

lemma testBit_pack15 (g : Fin 15 → Nat) (hg : ∀ j, g j < 2 ^ 16) (ei : Fin 15) (k : Nat) (hk : k < 16) :
    Nat.testBit (pack15 g) (ei.1 * 16 + k) = Nat.testBit (g ei) k := by
  dsimp [pack15]
  have hsh : ∀ (j : Fin 15) (m : Nat), m = j.1 * 16 →
      Nat.testBit (g j <<< m) (ei.1 * 16 + k) =
      if j = ei then Nat.testBit (g j) k else false :=
    fun j m hm => hm ▸ testBit_shift16_eq (g j) (hg j) j ei k hk
  have h0 : Nat.testBit (g 0) (ei.1 * 16 + k) = if (0 : Fin 15) = ei then Nat.testBit (g 0) k else false := by
    have := hsh 0 0 rfl; simpa using this
  simp only [Nat.testBit_or, h0, hsh 1 16 rfl, hsh 2 32 rfl, hsh 3 48 rfl, hsh 4 64 rfl,
    hsh 5 80 rfl, hsh 6 96 rfl, hsh 7 112 rfl, hsh 8 128 rfl, hsh 9 144 rfl,
    hsh 10 160 rfl, hsh 11 176 rfl, hsh 12 192 rfl, hsh 13 208 rfl, hsh 14 224 rfl]
  fin_cases ei <;> simp

lemma testBit_fastInitMask (S : Fin 6 → Fin 6) (M : Fin 4 → Nat) (ei : Fin 15) (a b : Fin 4) :
    Nat.testBit (fastInitMask S M) (bitPos ei a b) = Nat.testBit (initMask S M) (bitPos ei a b) := by
  rw [initMask, testBit_packBits]
  dsimp [fastInitMask, bitPos]
  rw [show ei.1 * 16 + a.1 * 4 + b.1 = ei.1 * 16 + (a.1 * 4 + b.1) by omega]
  rw [testBit_pack15 (edgeMask16 S M) (edgeMask16_lt S M) ei (a.1 * 4 + b.1) (by omega)]
  dsimp [edgeMask16, initMaskBit]
  split_ifs
  · revert a b; decide
  · revert a b; decide
  · revert a b; decide
  · revert a b; decide
  · exact testBit_pairMask16 (S (edgeOf ei).1) (S (edgeOf ei).2) a b

lemma testBit_fastInitForced (M : Fin 4 → Nat) (ei : Fin 15) (a b : Fin 4) :
    Nat.testBit (fastInitForced M) (bitPos ei a b) = Nat.testBit (initForced M) (bitPos ei a b) := by
  rw [initForced, testBit_packBits]
  dsimp [fastInitForced, bitPos]
  rw [show ei.1 * 16 + a.1 * 4 + b.1 = ei.1 * 16 + (a.1 * 4 + b.1) by omega]
  rw [testBit_pack15 (edgeForced16 M) (edgeForced16_lt M) ei (a.1 * 4 + b.1) (by omega)]
  dsimp [edgeForced16, initForcedBit]
  simp only [Nat.testBit_or]
  cases Nat.testBit (M 0) ei.1 <;> cases Nat.testBit (M 1) ei.1 <;>
    cases Nat.testBit (M 2) ei.1 <;> cases Nat.testBit (M 3) ei.1 <;> (revert a b; decide)

lemma stateSound_fastInit {F : Type*} [Zero F] (W : WeightsN 6 4 F) (S : Fin 6 → Fin 6) (M : Fin 4 → Nat)
    (hs : StateSound W (initMask S M) (initForced M)) :
    StateSound W (fastInitMask S M) (fastInitForced M) := by
  refine ⟨fun ei a b h => hs.1 ei a b ?_, fun ei a b h => hs.2 ei a b ?_⟩
  · rwa [← testBit_fastInitMask]
  · rwa [← testBit_fastInitForced]


end NoGo64

end KrennGu


