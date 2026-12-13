-- Prove2me | Definitions.hex_17.hex_3c.Def_DVFourier
-- name    : DVFourier
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:37:53.710924+00:00
-- url     : https://prove2.me/theorems/173cf038-c118-564a-9fa4-144f958be688
-- title:
--   Fourier coordinates of a finite Weyl representation
-- statement:
--   An alternating form supplies the phases of a Weyl representation. Tensoring two representations separates the core and residual coordinates. Fourier coefficients in the residual system give the corresponding projections and twirls.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.PhysicalWeyl, CapacityGap.CoreTensor, CapacityGap.ChartFourier, CapacityGap.AxisSpectrum.

import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection

section

/- CapacityGap.PhysicalWeyl -/
noncomputable section
namespace Nonadditivity.PhysicalWeyl

open Finset Submodule
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod p) E]

/-- Exponent for the phase on the basis vector x, with the first argument
in the isotropic subspace and the second in an arbitrary complement. -/
def phase (B : LinearMap.BilinForm (ZMod p) E) {L R : Submodule (ZMod p) E}
    (v : L × R) (x : R) : ZMod p :=
  B v.1.val x.val + B v.2.val x.val/2 + B v.1.val v.2.val/2

/-- The multiplier for two successive shifts. -/
theorem phase_add (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} (hi : L ≤ B.orthogonal L) (v w : L × R) (x : R) :
    phase B w x + phase B v (w.2+x) =
      B (v.1.val+v.2.val) (w.1.val+w.2.val)/2 + phase B (v+w) x := by
  have hll : B v.1.val w.1.val=0 := hi w.1.property _ v.1.property
  have hrl : B v.2.val w.1.val = -B w.1.val v.2.val := (ha.neg_eq _ _).symm
  simp [phase,map_add, hll,hrl]
  field_simp
  ring

/-- The shift-and-phase matrix on the full complement. -/
def matrix (B : LinearMap.BilinForm (ZMod p) E) {L R : Submodule (ZMod p) E}
    (v : L × R) : Matrix R R ℂ :=
  fun a b => if a = v.2+b then ZMod.stdAddChar (phase B v b) else 0

theorem zero (B : LinearMap.BilinForm (ZMod p) E) (L R : Submodule (ZMod p) E) :
    matrix B (0 : L×R) = 1 := by
  ext a b
  simp [matrix,phase,Matrix.one_apply]

theorem mul (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} [Fintype R] (hi : L ≤ B.orthogonal L) (v w : L × R) :
    matrix B v * matrix B w = ZMod.stdAddChar (B (v.1.val+v.2.val) (w.1.val+w.2.val)/2) • matrix B (v+w) := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single (w.2+b)]
  · simp only [matrix,Matrix.smul_apply,smul_eq_mul,Prod.snd_add,add_assoc]
    split_ifs
    · rw [mul_comm,← AddChar.map_add_eq_mul,phase_add B ha h₂ hi,AddChar.map_add_eq_mul]
    · simp
  · intro j _ hj
    simp [matrix,hj]
  · simp

theorem adjoint (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} (v : L × R) :
    (matrix B v)ᴴ = matrix B (-v) := by
  ext a b
  change star (if b = v.2 + a then _ else _) = _
  by_cases h : b = v.2+a
  · subst b
    have hneg : phase B (-v) (v.2+a) = -phase B v a := by
      simp [phase,map_add,ha v.2.val]
      field_simp
      ring
    simp only [matrix,Prod.snd_neg,neg_add_cancel_left,hneg]
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : a ≠ -v.2+b := by
      intro he
      apply h
      rw [he,add_neg_cancel_left]
    simp [matrix,h,h']

theorem trace (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate)
    {L R : Submodule (ZMod p) E} [Fintype R] (hi : L ≤ B.orthogonal L) (hc : IsCompl L R)
    (v : L × R) : (matrix B v).trace = if v=0 then (Fintype.card R : ℂ) else 0 := by
  classical
  by_cases hv : v=0
  · simp [hv,zero]
  rw [if_neg hv]
  by_cases hr : v.2=0
  · let ψ : AddChar R ℂ := ZMod.stdAddChar.compAddMonoidHom ((B v.1.val).comp R.subtype).toAddMonoidHom
    have hψ : ψ ≠ 0 := by
      intro he
      have hR (r : R) : B v.1.val r.val=0 := by
        apply ZMod.injective_stdAddChar
        change ψ r = _
        simp [he]
      have hL := hn.1 v.1.val (fun x => by
        obtain ⟨l,hl,r,hr',rfl⟩ : ∃ l ∈ L, ∃ r ∈ R, l+r=x := by
          rw [← Submodule.mem_sup,hc.sup_eq_top]; exact Submodule.mem_top
        have hh : B v.1.val l=0 := hi hl _ v.1.property
        simpa [hh] using! hR ⟨r,hr'⟩)
      exact hv (Prod.ext (Subtype.ext hL) hr)
    convert AddChar.sum_eq_zero_iff_ne_zero.mpr hψ using 1
    apply sum_congr rfl
    intro i _
    simp [Matrix.diag,matrix,phase,hr,ψ]
  · have ne (i : R) : i ≠ v.2+i := by
      intro he
      exact hr (add_right_cancel (b:=i) (show v.2+i=0+i by simpa using! he.symm))
    simp [Matrix.trace,Matrix.diag,matrix,ne]

/-- A nondegenerate alternating form on one displacement space has a
Weyl realization on a register with exactly half its coordinate dimension.
The same realization supplies all tensor powers. -/
theorem exists_representation [Fintype E] [DecidableEq E] [FiniteDimensional (ZMod p) E]
    (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) :
    ∃ R : Submodule (ZMod p) E, Module.finrank (ZMod p) R + Module.finrank (ZMod p) R =
      Module.finrank (ZMod p) E ∧ ∃ W : E → Matrix R R ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w)) ∧
      (∀ v, W (-v)=(W v)ᴴ) ∧
      (∀ v, (W v).trace = if v=0 then (Fintype.card R : ℂ) else 0) := by
  classical
  obtain ⟨L,R,heq,hc,dim⟩ := lagrangian B ha hn
  let e := (Submodule.prodEquivOfIsCompl L R hc).symm
  have split (v : E) : (e v).1.val+(e v).2.val=v := (Submodule.prodEquivOfIsCompl L R hc).apply_symm_apply v
  refine ⟨R,dim,fun v => matrix B (e v),?_,?_,?_,?_⟩
  · change matrix B (e 0) = 1
    rw [map_zero,zero]
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · intro v w
    simpa only [map_add,split] using! mul B ha h₂ heq.le (e v) (e w)
  · intro v
    change matrix B (e (-v)) = (matrix B (e v))ᴴ
    rw [map_neg,adjoint B ha h₂]
  · intro v
    simpa using! trace B hn heq.le hc (e v)

/-- The split-basis representation used in the physical matrix algebra has
the same alternating phase used by the expectation and radial bounds. -/
theorem alternating_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : RandomForm.UpperPairs ι → K) (v w : ι → K) :
    (ChartCore.matrix J).toBilin' v w = RandomForm.alternating J v w := by
  classical
  let A (i j : ι) := if h : i < j then J ⟨(i,j),h⟩ else 0
  have hA (i j : ι) : ChartCore.matrix J i j = A i j - A j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [ChartCore.matrix,A,h,h.not_gt]
    · simp [ChartCore.matrix,A,h]
    · simp [ChartCore.matrix,A,h,h.not_gt]
  have swap : (∑ i, ∑ j, v i * A j i * w j) = ∑ i, ∑ j, v j * A i j * w i := Finset.sum_comm
  rw [Matrix.toBilin'_apply]
  simp_rw [hA,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [swap,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_congr_set {e : ι × ι | e.1 < e.2}
    (fun e => v e.1 * A e.1 e.2 * w e.2 - v e.2 * A e.1 e.2 * w e.1)
    (fun e => J e * (v e.val.1*w e.val.2-v e.val.2*w e.val.1))
    (by rintro ⟨i,j⟩ h; change i < j at h; dsimp [A]; rw [dif_pos h]; ring)
    (by rintro ⟨i,j⟩ h; change ¬i < j at h; simp [A,h])

end Nonadditivity.PhysicalWeyl

end
end

section

/- CapacityGap.CoreTensor -/
noncomputable section
namespace Nonadditivity.CoreTensor
open Finset Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

/-- A matrix realization of a Weyl law on a specified register. -/
structure Representation (B : LinearMap.BilinForm (ZMod p) V) (d : Type*) [Fintype d] [DecidableEq d] where
  W : V → Matrix d d ℂ
  zero : W 0=1
  mul : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w)
  adjoint : ∀ v, W (-v)=(W v)ᴴ
  trace : ∀ v, (W v).trace=if v=0 then (Fintype.card d:ℂ) else 0

omit [DecidableEq V] in
/-- The ambient vector-space radical condition at a completed core implies
nondegeneracy on the core and on its orthogonal complement. -/
theorem residual_nondegenerate [FiniteDimensional (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (S : Submodule (ZMod p) V)
    (hcore : CoreCompletion.radical B S=⊥) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict S).Nondegenerate ∧ (B.restrict (B.orthogonal S)).Nondegenerate := by
  have coreAlt : (B.restrict S).IsAlt := fun x => ha x.val
  have ns : (B.restrict S).Nondegenerate := coreAlt.isRefl.nondegenerate_iff_separatingLeft.mpr (by
    intro x hx
    apply Subtype.ext
    have hmem : x.val ∈ CoreCompletion.radical B S := ⟨x.property,fun y hy => hx ⟨y,hy⟩⟩
    rwa [hcore] at hmem)
  have hcomp := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl ns
  refine ⟨hcomp,ns,?_⟩
  have hAlt : (B.restrict (B.orthogonal S)).IsAlt := fun x => ha x.val
  apply hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply Subtype.ext
  apply hn.1
  intro y
  obtain ⟨s,hs,t,ht,rfl⟩ : ∃ s ∈ S, ∃ t ∈ B.orthogonal S, s+t=y := by
    rw [←Submodule.mem_sup,hcomp.sup_eq_top]
    exact Submodule.mem_top
  have hxs := ha.isRefl s x.val (x.property s hs)
  have hxt : B x.val t=0 := hx ⟨t,ht⟩
  simp [hxs,hxt]

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
/-- Tensor products of the two Weyl systems give a representation with the
correct phase on the full displacement space. -/
def tensor (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (S : Submodule (ZMod p) V)
    (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) d)
    (C : Representation (B.restrict (B.orthogonal S)) e) : Representation B (d × e) := by
  let f := (S.prodEquivOfIsCompl (B.orthogonal S) hc).symm
  have split (v : V) : (f v).1.val + (f v).2.val = v := (S.prodEquivOfIsCompl (B.orthogonal S) hc).apply_symm_apply v
  have cross (s : S) (t : B.orthogonal S) : B s.val t.val=0 := t.property s.val s.property
  have phase (v w : V) : B v w = B (f v).1.val (f w).1.val + B (f v).2.val (f w).2.val := by
    calc
      _ = B ((f v).1.val+(f v).2.val) ((f w).1.val+(f w).2.val) := by rw [split,split]
      _ = _ := by simp [map_add,cross,ha.isRefl _ _ (cross (f w).1 (f v).2)]
  refine ⟨fun v => A.W (f v).1 ⊗ₖ C.W (f v).2,?_,?_,?_,?_⟩
  · simp [A.zero,C.zero]
  · intro v w
    rw [phase v w]
    simp only [←Matrix.mul_kronecker_mul,A.mul,C.mul,map_add,Prod.fst_add,Prod.snd_add,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,add_div,AddChar.map_add_eq_mul]
    rw [mul_comm (ZMod.stdAddChar _) (ZMod.stdAddChar _)]
    rfl
  · intro v
    simp [A.adjoint,C.adjoint,Matrix.conjTranspose_kronecker]
  · intro v
    simp only [Matrix.trace_kronecker,A.trace,C.trace,Fintype.card_prod,Nat.cast_mul]
    by_cases h : v=0
    · simp [h]
    · have hne : f v ≠ 0 := (map_ne_zero_iff _ f.injective).mpr h
      have hh : (f v).1≠0 ∨ (f v).2≠0 := by
        by_contra! hh
        exact hne (Prod.ext hh.1 hh.2)
      rcases hh with hh|hh <;> simp [h,hh]

end Nonadditivity.CoreTensor

end
end

section

/- CapacityGap.ChartFourier -/
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

def generators : Set (Matrix (M×R) (M×R) ℂ) :=
  {x | ∃ (u : U) (C : Matrix M M ℂ), x = C ⊗ₖ X.W u.val}

def algebra : StarSubalgebra ℂ (Matrix (M×R) (M×R) ℂ) :=
  StarAlgebra.adjoin ℂ (generators B X U)

omit [Fintype V] [Fintype M] [DecidableEq M] in
private theorem generator (C : Matrix M M ℂ) (u : U) :
    C ⊗ₖ X.W u.val ∈ Submodule.span ℂ (generators B X U) :=
  Submodule.subset_span ⟨u,C,rfl⟩

omit [Fintype M] [DecidableEq M] in
private theorem expand {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ Submodule.span ℂ (generators B X U)) :
    ∃ C : U → Matrix M M ℂ, x = ∑ u, C u ⊗ₖ X.W u.val := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,D,rfl⟩ := h
    refine ⟨fun u => if u=v then D else 0,?_⟩
    rw [sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := ia
    obtain ⟨D,rfl⟩ := ib
    exact ⟨fun u => C u + D u, by simp [Matrix.add_kronecker,Finset.sum_add_distrib]⟩
  | smul r a ha ia =>
    obtain ⟨C,rfl⟩ := ia
    exact ⟨fun u => r • C u, by simp [Matrix.smul_kronecker,Finset.smul_sum]⟩

private theorem algebra_in_span {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ algebra B X U) :
    x ∈ Submodule.span ℂ (generators B X U) := by
  let S := Submodule.span ℂ (generators (M:=M) B X U)
  change x ∈ StarAlgebra.adjoin ℂ (generators B X U) at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap a =>
    have one := generator B X U (1 : Matrix M M ℂ) 0
    have hone : (1 : Matrix (M×R) (M×R) ℂ) ∈ S := by simpa [X.zero] using! one
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a hone
  | add a b ha hb ia ib => exact S.add_mem ia ib
  | mul a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    obtain ⟨D,rfl⟩ := expand B X U ib
    rw [Finset.sum_mul]
    apply S.sum_mem
    intro v _
    rw [Finset.mul_sum]
    apply S.sum_mem
    intro w _
    rw [←Matrix.mul_kronecker_mul,X.mul,Matrix.kronecker_smul]
    exact S.smul_mem _ (generator B X U (C v*D w) (v+w))
  | star a ha ia =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    change (∑ w, C w ⊗ₖ X.W w.val)ᴴ ∈ S
    rw [Matrix.conjTranspose_sum]
    apply S.sum_mem
    intro v _
    rw [Matrix.conjTranspose_kronecker,←X.adjoint]
    exact generator B X U (C v)ᴴ (-v)

/-- Every element in the retained algebra expands over the retained labels. -/
theorem expansion_of_mem {A : Matrix (M×R) (M×R) ℂ} (hA : A ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, A = ∑ u, C u ⊗ₖ X.W u.val :=
  expand B X U (algebra_in_span B X U hA)

/-- The square root of a positive density in the mask algebra has a
Fourier expansion supported on the actual residual displacement subspace. -/
theorem sqrt_expansion [Nonempty R] {b : Matrix (M×R) (M×R) ℂ}
    (hb : b.PosSemidef) (hU : b ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt b =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) := by
  let S := algebra (M:=M) B X U
  letI : IsClosed (S : Set (Matrix (M×R) (M×R) ℂ)) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hroot : CFC.sqrt b ∈ S := by
    rw [CFC.sqrt_eq_real_sqrt b (Matrix.nonneg_iff_posSemidef.mpr hb)]
    exact cfcₙ_mem (𝕜':=ℂ) Real.sqrt hU
  obtain ⟨D,hD⟩ := expand B X U (algebra_in_span B X U hroot)
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨fun u => c • D u,?_⟩
  rw [hD]
  apply sum_congr rfl
  intro u _
  change _ = c⁻¹ • ((c • D u) ⊗ₖ X.W u.val)
  rw [Matrix.smul_kronecker,inv_smul_smul₀ hc]

omit [Fintype V] in
/-- Conjugation by the physical residual Weyl acts on each displacement
coefficient by its symplectic character. -/
theorem conjugate (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0) (v w : V) :
    X.W v * X.W w * (X.W v)ᴴ = ZMod.stdAddChar (B v w) • X.W w := by
  rw [←X.adjoint,X.mul,smul_mul_assoc,X.mul,smul_smul,←AddChar.map_add_eq_mul]
  have hp : B v w / 2 + B (v+w) (-v) / 2 = B v w := by
    have hneg := (ha.neg_eq v w).symm
    simp [map_add,ha v,hneg]
    field_simp
    ring
  rw [hp]
  simp

omit [Fintype V] in
theorem component_character (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    (y w : V) (C : Matrix M M ℂ) :
    ((1:Matrix M M ℂ) ⊗ₖ X.W y) * (C ⊗ₖ X.W w) * ((1:Matrix M M ℂ) ⊗ₖ X.W y)ᴴ =
      ZMod.stdAddChar (B y w) • (C ⊗ₖ X.W w) := by
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    conjugate B X ha h₂,Matrix.kronecker_smul]
  simp

/-- Exact orthogonality for the full residual Weyl characters, even if the
restriction to the retained labels is degenerate. -/
theorem characters (hn : B.Nondegenerate) (w t : V) :
    ∑ v, ZMod.stdAddChar (B v w) * star (ZMod.stdAddChar (B v t)) =
      if w=t then (Fintype.card V:ℂ) else 0 := by
  let ψ := ZMod.stdAddChar.compAddMonoidHom (B.flip (w-t)).toAddMonoidHom
  have term (v : V) : ZMod.stdAddChar (B v w)*star (ZMod.stdAddChar (B v t)) = ψ v := by
    have hn' : star (ZMod.stdAddChar (B v t)) = ZMod.stdAddChar (-B v t) := by
      rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
      exact (Circle.coe_inv_eq_conj _).symm
    change _ = ZMod.stdAddChar (B v (w-t))
    rw [hn',←AddChar.map_add_eq_mul,map_sub,sub_eq_add_neg]
  simp_rw [term]
  by_cases h : w=t
  · subst t
    simp [ψ]
  · rw [if_neg h]
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply sub_eq_zero.mp
    apply hn.2
    intro v
    apply ZMod.injective_stdAddChar
    change ψ v = _
    simp [hz]

end Nonadditivity.ChartFourier

end
end

section

/- CapacityGap.AxisSpectrum -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)

def coeff (x j : ZMod p) : ℂ := (p : ℂ)⁻¹ * ZMod.stdAddChar (-x*j)

def projection (x : ZMod p) : Matrix R R ℂ := ∑ j, coeff x j • X.W (j • v)

private theorem sum_char (k : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (k*j) = if k=0 then (p:ℂ) else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft k)
    change ∑ j : ZMod p, ψ j=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply ZMod.injective_stdAddChar
    have he : ψ 1=1 := by simp [hz]
    simpa [ψ] using! he

include ha in
private theorem same_axis (j k : ZMod p) : X.W (j • v)*X.W (k • v) = X.W ((j+k) • v) := by
  simp [X.mul,ha v,add_smul]

include ha in
theorem eigen (j x : ZMod p) :
    X.W (j • v)*projection B X v x = ZMod.stdAddChar (x*j) • projection B X v x := by
  unfold projection
  rw [Matrix.mul_sum,Finset.smul_sum]
  simp only [Matrix.mul_smul,same_axis B X ha v]
  let f (k : ZMod p) := (ZMod.stdAddChar (x*j)*coeff x k) • X.W (k • v)
  have he (k : ZMod p) : coeff x k = ZMod.stdAddChar (x*j)*coeff x (j+k) := by
    simp only [coeff]
    rw [mul_left_comm,←AddChar.map_add_eq_mul]
    congr 2
    ring
  calc
    _ = ∑ k : ZMod p, f (j+k) := Finset.sum_congr rfl (fun k _ => by rw [he k])
    _ = ∑ k : ZMod p, f k := Equiv.sum_comp (Equiv.addLeft j) f
    _ = _ := by simp only [f,smul_smul]

include ha in
/-- Different spectral blocks are orthogonal. -/
theorem mul_projection (x y : ZMod p) :
    projection B X v x * projection B X v y = if x=y then projection B X v y else 0 := by
  rw [projection,Matrix.sum_mul]
  simp only [Matrix.smul_mul,eigen B X ha v,smul_smul,←Finset.sum_smul]
  have h (j : ZMod p) : coeff x j*ZMod.stdAddChar (y*j) =
      (p:ℂ)⁻¹*ZMod.stdAddChar ((y-x)*j) := by
    rw [coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h,←Finset.mul_sum,sum_char]
  by_cases e : x=y
  · subst y; simp [(Fact.out : p.Prime).ne_zero]
  · simp [e,sub_ne_zero.mpr (Ne.symm e)]

/-- The spectral projections sum to identity, also on a multiple-copy
realization of the cyclic Weyl action. -/
theorem sum_projection : ∑ x, projection B X v x=1 := by
  unfold projection
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (j x : ZMod p) : -x*j=(-j)*x := by ring
  simp only [coeff,h,←Finset.mul_sum,sum_char,neg_eq_zero,mul_ite,mul_zero,ite_smul,zero_smul]
  simp [X.zero,(Fact.out : p.Prime).ne_zero]

theorem trace_projection (hv : v ≠ 0) (x : ZMod p) :
    (projection B X v x).trace=(p:ℂ)⁻¹ * Fintype.card R := by
  simp only [projection,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,X.trace,smul_eq_zero,hv,
    or_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [coeff]

private theorem star_char (a : ZMod p) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem hermitian (x : ZMod p) : (projection B X v x).IsHermitian := by
  change (projection B X v x)ᴴ=_
  unfold projection
  rw [Matrix.conjTranspose_sum]
  have he (j : ZMod p) : (coeff x j • X.W (j • v))ᴴ = coeff x (-j) • X.W ((-j) • v) := by
    rw [Matrix.conjTranspose_smul,neg_smul,X.adjoint]
    congr 1
    change star (coeff x j)=coeff x (-j)
    simp [coeff,star_char]
  simp only [he]
  exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun j => coeff x j • X.W (j • v))

include ha in
/-- Conjugation by a word displaces the cyclic eigenvalue by its measured symplectic pairing. -/
theorem shift [Fintype V] [Nonempty R] (h₂ : (2:ZMod p)≠0) (w : V) (x : ZMod p) :
    X.W w*projection B X v x = projection B X v (x+B v w)*X.W w := by
  have hm : X.W w*projection B X v x*(X.W w)ᴴ = projection B X v (x+B v w) := by
    unfold projection
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      ChartFourier.conjugate B X ha h₂,smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [coeff,coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    simp [(ha.neg_eq v w).symm]
    ring
  have hu := (Unitary.mem_iff.mp (WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero w)).1
  have h := congrArg (fun z => z*X.W w) hm
  simpa only [Matrix.mul_assoc,show (X.W w)ᴴ*X.W w=1 from hu,Matrix.mul_one] using! h

end Nonadditivity.AxisSpectrum

end
end

section

/- CapacityGap.ResidualTwirl -/
noncomputable section
namespace Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)

def twirl (b : Matrix (M×R) (M×R) ℂ) : Matrix (M×R) (M×R) ℂ :=
  (Fintype.card (B.orthogonal U):ℂ)⁻¹ • ∑ y : B.orthogonal U,
    ((1:Matrix M M ℂ) ⊗ₖ X.W y.val) * b * ((1:Matrix M M ℂ) ⊗ₖ X.W y.val)ᴴ

omit [FiniteDimensional (ZMod p) V] [Fintype M] [DecidableEq M] in
/-- Coefficients in the full residual Weyl basis can be extracted independently
for every memory pair of indices. -/
theorem expand_full (ha : B.IsAlt) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (b : Matrix (M×R) (M×R) ℂ) :
    ∃ C : V → Matrix M M ℂ, b = ∑ w, C w ⊗ₖ X.W w := by
  classical
  let f := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B X.W ha X.mul X.adjoint X.trace)
    (by simpa [Module.finrank_matrix] using! hd)
  have hf : (f : V → Matrix R R ℂ)=X.W := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let slice (i j : M) : Matrix R R ℂ := fun r s => b (i,r) (j,s)
  let C (w : V) : Matrix M M ℂ := fun i j => (f.repr (slice i j)) w
  refine ⟨C,Matrix.ext ?_⟩
  rintro ⟨i,r⟩ ⟨j,s⟩
  have h := congrFun (congrFun (f.sum_repr (slice i j)) r) s
  simpa only [hf,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,C,slice] using! h.symm

omit [DecidableEq V] in
private theorem sum_character (ha : B.IsAlt) (hn : B.Nondegenerate) (w : V) :
    ∑ y : B.orthogonal U, ZMod.stdAddChar (B y.val w) =
      if w∈U then (Fintype.card (B.orthogonal U):ℂ) else 0 := by
  by_cases h : w ∈ U
  · have zero (y : B.orthogonal U) : B y.val w=0 := ha.isRefl _ _ (y.property _ h)
    simp [zero,h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom ((B.flip w).comp (B.orthogonal U).subtype).toAddMonoidHom
    change ∑ y, ψ y=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    rw [←LinearMap.BilinForm.orthogonal_orthogonal hn ha.isRefl U]
    intro y hy
    change B y w=0
    apply ZMod.injective_stdAddChar
    change ψ ⟨y,hy⟩=_
    simp [hz]

omit [Nonempty R] in
/-- Averaging the conjugations removes exactly the displacement components
outside U. The statement applies to arbitrary memory operators. -/
theorem twirl_component (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (w : V) (C : Matrix M M ℂ) :
    twirl B X U (C ⊗ₖ X.W w) = if w∈U then C ⊗ₖ X.W w else 0 := by
  unfold twirl
  simp_rw [component_character B X ha h₂]
  rw [←Finset.sum_smul,sum_character B U ha hn w]
  split_ifs
  · exact inv_smul_smul₀ (show (Fintype.card (B.orthogonal U):ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero) _
  · simp

/-- The input to the supported square-root Fourier expansion is an actual
uniform Weyl twirl of an arbitrary full-register matrix. -/
theorem twirl_mem (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (b : Matrix (M×R) (M×R) ℂ) :
    twirl B X U b ∈ algebra B X U := by
  obtain ⟨C,hC⟩ := expand_full B X ha hd b
  rw [hC]
  have lin : twirl B X U (∑ v, C v ⊗ₖ X.W v) = ∑ v, twirl B X U (C v ⊗ₖ X.W v) := by
    unfold twirl
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.smul_sum]
  rw [lin]
  apply (algebra B X U).sum_mem
  intro w _
  rw [twirl_component B X U ha hn h₂]
  split_ifs with hw
  · exact StarAlgebra.subset_adjoin ℂ (generators B X U) ⟨⟨w,hw⟩,C w,rfl⟩
  · exact (algebra B X U).zero_mem

omit [FiniteDimensional (ZMod p) V] [Nonempty R] in
theorem twirl_positive {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    (twirl B X U b).PosSemidef := by
  unfold twirl
  apply Matrix.nonneg_iff_posSemidef.mp
  apply smul_nonneg (by positivity)
  exact (Matrix.posSemidef_sum _ (fun y _ => hb.mul_mul_conjTranspose_same _)).nonneg

/-- The square root of the actual enlarged residual output has coefficients
only on its retained subspace. -/
theorem sqrt_twirl (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt (twirl B X U b) =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) :=
  sqrt_expansion B X U (twirl_positive B X U hb) (twirl_mem B X U ha hn h₂ hd b)

end Nonadditivity.ResidualTwirl

end
end


