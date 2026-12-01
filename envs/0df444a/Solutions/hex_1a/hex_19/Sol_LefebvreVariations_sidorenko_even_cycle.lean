-- Prove2me | solution 1 for LefebvreVariations.sidorenko_even_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:49:01.378997+00:00
-- url     : https://prove2.me/submissions/6fa7b9f1-f55f-46dc-93d8-79b73fe9021f

import Definitions.hex_32.hex_fb.Def_TenChallenges_Sidorenko
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


open SimpleGraph

namespace LefebvreVariations

set_option maxHeartbeats 800000
open Matrix

private theorem walk_cycle_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (hm : 3 ≤ m) :
    (Matrix.trace (G.adjMatrix ℝ ^ m)) ≤
      (Nat.card {f : Fin m → V // ∀ ⦃a b⦄, (cycleGraph m).Adj a b → G.Adj (f a) (f b)} : ℝ) := by
  classical
  let W := Σ a : V, {p : G.Walk a a // p.length = m}
  let H := {f : Fin m → V // ∀ ⦃a b⦄, (cycleGraph m).Adj a b → G.Adj (f a) (f b)}
  let F (p : W) (i : Fin m) := p.2.1.getVert i.val
  have ha (a b : Fin m) (h : (b-a).val = 1) :
      a.val+1 = b.val ∨ (a.val+1 = m ∧ b.val=0) := by
    have hh := Fin.intCast_val_sub_eq_sub_add_ite b a
    rw [h] at hh
    have h1 := a.isLt
    have h2 := b.isLt
    by_cases hle : a ≤ b
    · rw [if_pos hle] at hh
      omega
    · rw [if_neg hle] at hh
      omega
  have hstep (p : W) (a b : Fin m) (h : (b-a).val = 1) : G.Adj (F p a) (F p b) := by
    have ht := p.2.1.adj_getVert_succ (i := a.val) (by rw [p.2.2]; exact a.isLt)
    dsimp [F]
    rcases ha a b h with hb | ⟨hm',hb⟩
    · rwa [hb] at ht
    · have hend : p.2.1.getVert m = p.1 :=
        (congrArg p.2.1.getVert p.2.2).symm.trans p.2.1.getVert_length
      rw [hm',hend] at ht
      simpa only [hb,Walk.getVert_zero] using ht
  let f (p : W) : H := ⟨F p,fun a b h => by
    rcases cycleGraph_adj'.mp h with h | h
    · exact (hstep p b a h).symm
    · exact hstep p a b h⟩
  have hi : Function.Injective f := by
    rintro ⟨a,⟨p,hp⟩⟩ ⟨b,⟨q,hq⟩⟩ he
    have he' (i : Fin m) : p.getVert i.val = q.getVert i.val :=
      congrFun (congrArg Subtype.val he) i
    have hab : a=b := by simpa only [Walk.getVert_zero] using he' ⟨0,by omega⟩
    subst b
    have hpq : p=q := by
      apply Walk.ext_support
      apply List.ext_getElem
      · rw [Walk.length_support,Walk.length_support,hp,hq]
      · intro i hpi hqi
        rw [p.support_getElem_eq_getVert hpi,q.support_getElem_eq_getVert hqi]
        by_cases hi : i < m
        · exact he' ⟨i,hi⟩
        · have hl : i=m := by rw [Walk.length_support,hp] at hpi; omega
          rw [hl,← hp,Walk.getVert_length, hp, ←hq,Walk.getVert_length]
    subst q
    rfl
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective f hi
  have hcount : Matrix.trace (G.adjMatrix ℝ ^ m) = (Fintype.card W : ℝ) := by
    simp only [W,Fintype.card_sigma,Nat.cast_sum,Matrix.trace,Matrix.diag_apply,G.adjMatrix_pow_apply_eq_card_walk]
    apply Finset.sum_congr rfl
    intro i hi
    exact_mod_cast Fintype.card_congr (Equiv.refl {p : G.Walk i i // p.length = m})
  rw [hcount]
  exact_mod_cast h

private theorem finite_spectral_moment {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (k : ℕ)
    (hn : 0 ≤ (1 : V → ℝ) ⬝ᵥ (A *ᵥ (1 : V → ℝ))) :
    (((1 : V → ℝ) ⬝ᵥ (A *ᵥ (1 : V → ℝ))) / (Fintype.card V : ℝ)) ^ (2*k) ≤
      Matrix.trace (A ^ (2*k)) := by
  let U := hA.eigenvectorUnitary
  let B : Matrix V V ℝ := (U : Matrix V V ℝ)
  let L := hA.eigenvalues
  let D := Matrix.diagonal L
  let x : V → ℝ := (star B) *ᵥ (1 : V → ℝ)
  have hD : A = B * D * star B := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using hA.spectral_theorem
  have hU : B * star B = 1 := Unitary.coe_mul_star_self U
  have htrans : Bᵀ = star B := by ext i j; rfl
  have hdot (y : V → ℝ) : (1 : V → ℝ) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,htrans]
  have hx : ∑ i, x i ^ 2 = (Fintype.card V : ℝ) := by
    have h1 : B *ᵥ x = (1 : V → ℝ) := by
      rw [show x = star B *ᵥ (1:V→ℝ) from rfl,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
    have hh := hdot x
    rw [h1] at hh
    simpa [dotProduct,pow_two] using hh.symm
  have hRay : (1 : V → ℝ) ⬝ᵥ (A *ᵥ (1 : V → ℝ)) = ∑ i, L i * x i ^ 2 := by
    rw [hD,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    change (1 : V → ℝ) ⬝ᵥ (B *ᵥ (D *ᵥ x)) = _
    rw [hdot]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [D,Matrix.mulVec_diagonal,Pow.pow]
    ring
  obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image L Finset.univ_nonempty
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmax : ((1 : V → ℝ) ⬝ᵥ (A *ᵥ (1 : V → ℝ))) / (Fintype.card V : ℝ) ≤ L j := by
    apply (div_le_iff₀ hc).2
    rw [hRay,← hx,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (sq_nonneg _))
  have hpow : A ^ (2*k) = B * (D ^ (2*k)) * star B := by
    calc
      _ = (Unitary.conjStarAlgAut ℝ _ U D) ^ (2*k) := congrArg (fun T : Matrix V V ℝ => T ^ (2*k)) hD
      _ = _ := by rw [← map_pow,Unitary.conjStarAlgAut_apply]
  have hTr : Matrix.trace (A ^ (2*k)) = ∑ i, L i ^ (2*k) := by
    rw [hpow,Matrix.trace_mul_comm,← Matrix.mul_assoc,Unitary.coe_star_mul_self U,Matrix.one_mul]
    simp [D,Matrix.diagonal_pow]
  rw [hTr]
  refine (pow_le_pow_left₀ (div_nonneg hn hc.le) hmax _).trans ?_
  exact Finset.single_le_sum (f := fun i => L i ^ (2*k)) (fun i _ => by rw [mul_comm 2 k,pow_mul]; exact sq_nonneg _) hj

/-- Sidorenko's conjecture (Challenge 04), the even cycles `C_{2k}` (`k = 2` is the
rung `r = 2` already settled; `k = 3` is the first cycle with `3` vertices on each side).
`hom(C_{2k}, G) = tr(A^{2k}) = ∑ λ_i^{2k} ≥ λ_max^{2k}`, and the Rayleigh quotient gives
`λ_max ≥ 1ᵀA1 / n`, so `t(C_{2k}, G) ≥ (1ᵀA1 / n²)^{2k} = t(K_2, G)^{2k}`.
Source: Sidorenko, "A correlation inequality for bipartite graphs", Graphs Combin. 9
(1993), 201-204 (even cycles; exact theorem number not verified); see also Lovász,
*Large Networks and Graph Limits*, AMS 2012, Section 2.1 (even cycles via the spectral
formula for the cycle density). -/
theorem _root_.solution (k : ℕ) (hk : 2 ≤ k) {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    SidorenkoFor (cycleGraph (2 * k)) G := by
  classical
  rw [SidorenkoFor,homDensity,homDensity]
  simp only [Fintype.card_fin]
  have he : Nat.card (cycleGraph (2*k)).edgeSet = 2*k := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
    have hd' (m : ℕ) (hm : 3 ≤ m) (v : Fin m) : (cycleGraph m).degree v = 2 := by
      cases m with
      | zero => omega
      | succ a =>
        cases a with
        | zero => omega
        | succ b =>
          cases b with
          | zero => omega
          | succ c => exact SimpleGraph.cycleGraph_degree_three_le (n := c)
    have hd := hd' (2*k) (by omega)
    have hh := (cycleGraph (2*k)).sum_degrees_eq_twice_card_edges
    have hs : (∑ _ : Fin (2*k), (2:ℕ)) = 2*k*2 := by simp
    rw [show (∑ v : Fin (2*k), (cycleGraph (2*k)).degree v) = ∑ _ : Fin (2*k), (2:ℕ) from Finset.sum_congr rfl (fun v _ => hd v), hs] at hh
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by nlinarith only [hh])
  rw [he]
  let K2 := {f : Fin 2 → V // ∀ ⦃a b⦄, (completeGraph (Fin 2)).Adj a b → G.Adj (f a) (f b)}
  let d (f : K2) : G.Dart := ⟨(f.1 0,f.1 1),f.2 (by decide : (completeGraph (Fin 2)).Adj 0 1)⟩
  have hd : Function.Injective d := by
    intro a b h
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun v : G.Dart => v.fst) h
    · exact congrArg (fun v : G.Dart => v.snd) h
  have hD : (Nat.card K2 : ℝ) ≤ (Fintype.card G.Dart : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_le_of_injective d hd
  let N : ℝ := Fintype.card V
  let A := G.adjMatrix ℝ
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card G.Dart : ℝ) = (1 : V→ℝ) ⬝ᵥ (A *ᵥ (1:V→ℝ)) := by
    rw [dotProduct_comm]
    exact G.natCast_card_dart_eq_dotProduct
  have hh := finite_spectral_moment A
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))) k
    (by rw [← hcard]; positivity)
  have hC := walk_cycle_bound G (2*k) (by omega)
  change ((Nat.card K2 : ℝ) / N^2) ^ (2*k) ≤ _ / N^(2*k)
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hD (by positivity)) _).trans ?_
  rw [hcard]
  have hd' : ((1 : V→ℝ) ⬝ᵥ (A *ᵥ (1:V→ℝ))) / N^2 =
      (((1 : V→ℝ) ⬝ᵥ (A *ᵥ (1:V→ℝ))) / N) / N := by
    rw [div_div,pow_two]
  rw [hd',div_pow]
  exact div_le_div_of_nonneg_right (hh.trans hC) (by positivity)


end LefebvreVariations
