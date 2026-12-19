-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.invariantHermitianForm
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T16:46:23.274281+00:00
-- url     : https://prove2.me/submissions/c1eefdce-79ce-4b1f-b883-f8712883385d

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

namespace Invariant
open Matrix
abbrev Mat (I : Type) := Matrix I I ℂ
def mu (i j : I) : Mat I := single i j 1
variable {b : Mat I → Mat I → ℂ}
def Inv (b : Mat I → Mat I → ℂ) := ∀ (U : Matrix.unitaryGroup I ℂ) V W,
  b (U.val * V * U.valᴴ) (U.val * W * U.valᴴ) = b V W

lemma perm (h : Inv b) (p : Equiv.Perm I) (i j : I) :
    b (mu (p i) (p i)) (mu (p j) (p j)) = b (mu i i) (mu j j) := by
  let U : Mat I := Matrix.of fun x y => if p.symm x = y then 1 else 0
  have hu : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    ext x y
    simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,Matrix.one_apply,apply_ite,eq_comm]
  have he (k : I) : U * mu k k * Uᴴ = mu (p k) (p k) := by
    ext x y
    have g : k = p.symm x ↔ p k = x := by rw [Equiv.eq_symm_apply]
    have f : k = p.symm y ↔ p k = y := by rw [Equiv.eq_symm_apply]
    have act (B : Mat I) : (U * B * Uᴴ) x y = B (p.symm x) (p.symm y) := by
      simp [U,Matrix.mul_apply,conjTranspose_apply,ite_mul,mul_ite,apply_ite]
    rw [act]; simp [mu,single_apply,g,f]
  simpa only [he] using h ⟨U,hu⟩ (mu i i) (mu j j)

lemma coeff [Nonempty I] (h : Inv b) :
    ∃ a c : ℂ, ∀ i j : I, b (mu i i) (mu j j) = (if i = j then a else 0) + c := by
  obtain ⟨x⟩ := ‹Nonempty I›
  by_cases hx : ∃ y, x ≠ y
  · obtain ⟨y,hy⟩ := hx
    refine ⟨b (mu x x) (mu x x) - b (mu x x) (mu y y), b (mu x x) (mu y y),fun i j => ?_⟩
    by_cases hij : i = j
    · subst j; simpa using perm h (Equiv.swap x i) x x
    let σ := Equiv.swap x i
    have he : σ x = i := Equiv.swap_apply_left _ _
    have hne : σ y ≠ i := he ▸ σ.injective.ne (Ne.symm hy)
    have e := perm h (σ.trans (Equiv.swap (σ y) j)) x y
    simpa [he,Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hij,hij] using e
  · push Not at hx
    refine ⟨0,b (mu x x) (mu x x),fun i j => ?_⟩
    rw [← hx i,← hx j]; simp

lemma off (hb : HermitianForm b) (h : Inv b) (i j k : I) (hj : j ≠ k) :
    b (mu i i) (mu j k) = 0 := by
  let d : I → ℂ := fun x => if x = j then -1 else 1
  let U := diagonal d
  have hu : Uᴴ = U := by
    ext x y
    by_cases e : x = y
    · subst y; by_cases g : x = j <;> simp [U,d,g]
    simp [U,conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  have un : U ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,hu]
    unfold U
    rw [diagonal_mul_diagonal,show (fun x => d x * d x) = fun _ => 1 by funext t; unfold d; split <;> simp,diagonal_one]
  have eval (x y : I) : U * mu x y * Uᴴ = (d x * d y) • mu x y := by
    rw [hu]
    ext u v
    simp only [U,mu,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,single_apply]
    split
    · rename_i he; rw [he.1,he.2]; simp
    · simp
  have g := h ⟨U,un⟩ (mu i i) (mu j k)
  change b (U * mu i i * Uᴴ) (U * mu j k * Uᴴ) = _ at g
  rw [eval,eval,show d i * d i = 1 by unfold d; split <;> simp,one_smul,hb.2.2.2.1,
    show d j * d k = -1 by simp [d,Ne.symm hj]] at g
  linear_combination -g / 2

lemma right (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (i : I) (W : Mat I) : b (mu i i) W = a * W i i + c * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := b (mu i i)
    map_zero' := by simpa using hb.2.2.2.1 0 (mu i i) (0:Mat I)
    map_add' := hb.2.2.1 (mu i i) }
  have hs (j k : I) : f (single j k (W j k)) =
      if k = j then (if i = j then a * W j j else 0) + c * W j j else 0 := by
    have ee : single j k (W j k) = (W j k) • mu j k := by simp [mu,smul_single]
    change b (mu i i) _ = _
    rw [ee,hb.2.2.2.1]
    by_cases g : k = j
    · subst k
      rw [he,if_pos rfl]
      split <;> ring
    rw [if_neg g,off hb h _ _ _ (Ne.symm g),mul_zero]
  change f W = _
  conv => lhs; rw [matrix_eq_sum_single W]
  simp only [map_sum,hs,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_add_distrib,
    Finset.sum_ite_eq,← Finset.mul_sum,Matrix.trace,Matrix.diag_apply]

lemma diag (hb : HermitianForm b) (h : Inv b) (a c : ℂ)
    (he : ∀ i j, b (mu i i) (mu j j) = (if i = j then a else 0) + c)
    (d : I → ℂ) (W : Mat I) : b (diagonal d) W =
    a * ((diagonal d)ᴴ * W).trace + c * (diagonal d)ᴴ.trace * W.trace := by
  let f : Mat I →+ ℂ := {
    toFun := fun X => b X W
    map_zero' := by simpa using hb.2.1 0 (0:Mat I) W
    map_add' := fun X Y => hb.1 X Y W }
  have hs (i : I) : f (single i i (d i)) = conj (d i) * (a * W i i + c * W.trace) := by
    change b _ _ = _
    rw [show single i i (d i) = (d i) • mu i i by simp [mu,smul_single],
      hb.2.1,right hb h a c he]
  have ed : (diagonal d)ᴴ = diagonal (fun i => conj (d i)) := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
  change f (diagonal d) = _
  rw [ed,← sum_single_eq_diagonal d,map_sum,trace_diagonal]
  have eq : (diagonal (fun i => conj (d i)) * W).trace = ∑ i, conj (d i) * W i i := by
    simp [Matrix.trace,diagonal_mul]
  rw [eq,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  simp only [hs]
  exact Finset.sum_congr rfl fun i _ => by ring

end Invariant
open Invariant Matrix

theorem solution [Nonempty I]
    (b : Matrix I I ℂ → Matrix I I ℂ → ℂ) (hb : HermitianForm b)
    (hinv : ∀ (U : Matrix.unitaryGroup I ℂ) V W,
      b ((U : Matrix I I ℂ) * V * (U : Matrix I I ℂ)ᴴ)
        ((U : Matrix I I ℂ) * W * (U : Matrix I I ℂ)ᴴ) = b V W) :
    ∃ alpha beta : ℂ, ∀ V W,
      b V W = alpha * (Vᴴ * W).trace + beta * (Vᴴ).trace * W.trace := by
  obtain ⟨a,c,he⟩ := Invariant.coeff (b := b) hinv
  refine ⟨a,c,fun V W => ?_⟩
  let F := fun X : Mat I => b X W - (a * (Xᴴ * W).trace + c * Xᴴ.trace * W.trace)
  have herm (X : Mat I) (h : X.IsHermitian) : F X = 0 := by
    let U := h.eigenvectorUnitary
    let D := diagonal (fun i => (h.eigenvalues i : ℂ))
    have hu : U.val * U.valᴴ = 1 := U.property.2
    have hx : X = U.val * D * U.valᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    have e := hinv U D (U.valᴴ * W * U.val)
    rw [← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,hu,Matrix.one_mul,
      Matrix.mul_assoc W,hu,Matrix.mul_one] at e
    unfold F
    rw [hx,e,Invariant.diag hb hinv a c he,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc U.val Dᴴ,
      trace_mul_cycle U.val Dᴴ U.valᴴ]
    have hv : U.valᴴ * U.val = 1 := U.property.1
    rw [hv,Matrix.one_mul,Matrix.mul_assoc _ U.valᴴ W,trace_mul_cycle U.val Dᴴ,
      trace_mul_comm _ Dᴴ]
    rw [trace_mul_cycle U.valᴴ W U.val,hu,Matrix.one_mul]
    simp only [Matrix.mul_assoc,sub_self,D]
  have add (X Y : Mat I) : F (X + Y) = F X + F Y := by
    unfold F
    rw [hb.1,conjTranspose_add,Matrix.add_mul,trace_add,trace_add]; ring
  have scale (r : ℂ) (X : Mat I) : F (r • X) = conj r * F X := by
    unfold F
    rw [hb.2.1,conjTranspose_smul,Matrix.smul_mul,trace_smul,trace_smul,← starRingEnd_apply,
      smul_eq_mul,smul_eq_mul]; ring
  have u := herm (V + Vᴴ) (by unfold Matrix.IsHermitian; simp [add_comm])
  have v := herm (Complex.I • V + (-Complex.I) • Vᴴ) (by
    unfold Matrix.IsHermitian
    simp [conjTranspose_smul,← starRingEnd_apply,add_comm])
  rw [add] at u
  rw [add,scale,scale,map_neg,Complex.conj_I,neg_neg] at v
  have hv : F V = F Vᴴ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show Complex.I * (F V - F Vᴴ) = 0 by linear_combination -v)).resolve_left
    exact Complex.I_ne_zero
  apply sub_eq_zero.mp
  change F V = 0
  linear_combination (u + hv) / 2

end
