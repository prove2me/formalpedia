-- Prove2me | Definitions.hex_44.hex_03.Def_ZF192Chunk10_g2u
-- name    : ZF192Chunk10_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:24:13.595976+00:00
-- url     : https://prove2.me/theorems/4403d2a9-b1f7-5389-8057-91c1ff1f567f
-- title:
--   ZF192Chunk10_g2u
-- statement:
--   ZF192Chunk10_g2u is chunk 10 of the ZF192 definition chain in the Palomar ZF192 development, importing the published server module Def_ZF192Chunk09_g2u. It carries the coding/pairing and list-decoder units preserved verbatim from the keeper body modulo the single recorded import repoint. Formalization Note: Definitions-chunk submission; predecessor Def_ZF192Chunk09_g2u SERVER (PUBLISHED run482 4th poll, job 3858bef9, tid f0e98b76, server sha c1a74d9a); body byte-identical to keeper ZF192Chunk10 modulo ONLY L3 import repoint Def_ZF192Chunk09 -> Def_ZF192Chunk09_g2u; FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix-reg/prelude/native_decide/sorry/admit/maxHeartbeats absent; no prefix registrations in this chunk, so Chunk08/09 prefix precedent not invoked); keeper metadata STAGED-VALIDATED-PRESTAGE publishable with own EXIT0 5.5s; gate482 own olean-deleted rebuild EXIT0 Built 3.5s WALL 4.2s <=120s pinned v4.33.1 shared-cache zf192 sandbox, FULL64 recomputed fresh == keeper metadata.

module

public import Definitions.hex_f0.hex_e9.Def_ZF192Chunk09_g2u
public import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section

section
/-! unit: ZF192Support.Coding.Pairing.Model (from ZF192Support/Coding/Pairing/Model.lean) -/
section

/-! # Cantor pairing in models of arithmetic -/

namespace ZF192Support.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def cantorDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 2, Semiterm.bvar 0]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.bvar 2]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.bvar 2]), Semiterm.numeral 1])]), (Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 2, Semiterm.bvar 2])])])

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma succ_product_even (s : V) : ∃ h : V, 2 * h = s * (s + 1) := by
  have h : Even (s * (s + 1)) := by
    obtain ⟨x, hx | hx⟩ := even_or_odd s
    · exact (even_iff_two_dvd.mpr ⟨x, hx⟩).mul_right _
    · exact (show Odd s from ⟨x, hx⟩).add_one.mul_left _
  obtain ⟨x, hx⟩ := even_iff_two_dvd.mp h
  exact ⟨x, hx.symm⟩

lemma cantor_existsUnique (a b : V) : ∃! z : V, 2 * z = (a + b) * (a + b + 1) + 2 * b := by
  obtain ⟨h, hh⟩ := succ_product_even (a + b)
  refine ⟨h + b, ?_, fun y hy => ?_⟩
  · show 2 * (h + b) = _
    rw [mul_add, hh]
  · show y = h + b
    apply mul_left_cancel₀ (by simp : (2 : V) ≠ 0)
    rw [show 2 * y = _ from hy, mul_add (2 : V) h b, hh]

/-- Cantor pairing in a model. -/
noncomputable def cantor (a b : V) : V := Classical.choose! (cantor_existsUnique a b)

lemma two_mul_cantor (a b : V) : 2 * cantor a b = (a + b) * (a + b + 1) + 2 * b :=
  Classical.choose!_spec (cantor_existsUnique a b)

lemma cantor_eq_iff {a b z : V} : z = cantor a b ↔ 2 * z = (a + b) * (a + b + 1) + 2 * b :=
  ⟨fun h => h ▸ two_mul_cantor a b,
    fun h => (cantor_existsUnique a b).unique h (two_mul_cantor a b)⟩

instance cantor_defined : 𝚺ᴬ₀-Function₂ (cantor : V → V → V) via cantorDef :=
  .mk fun v => by simp [cantorDef, cantor_eq_iff]

end

lemma cantor_nat (a b : ℕ) : cantor a b = CCodeSoundness.cantor a b := by
  exact (cantor_eq_iff.mpr (CCodeSoundness.cantor_double a b)).symm

end ZF192Support.Internal
end

section
/-! unit: ZF192Support.Coding.Pairing.CantorGraph (from ZF192Support/Coding/Pairing/CantorGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open CCodeSoundness

def exactCantorGraph : 𝚺ᴬ₁.Semisentence 3 := ZF192Support.Internal.cantorDef.ofZero _

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma exactCantorGraph_total : GraphTotalIn (M := M) exactCantorGraph := by
 intro v
 simp [exactCantorGraph, existsUnique_eq]

noncomputable def modelCantor (a b : M) : M := graphValue exactCantorGraph exactCantorGraph_total ![a,b]

lemma modelCantor_equation (a b : M) :
 2*modelCantor a b=(a+b)*((a+b)+1)+2*b := by
 have h := (graphValue_spec exactCantorGraph exactCantorGraph_total (modelCantor a b) ![a,b]).mpr rfl
 exact ZF192Support.Internal.cantor_eq_iff.mp (by simpa [exactCantorGraph] using h)

lemma modelCantor_unique (a b z : M) (h : 2*z=(a+b)*((a+b)+1)+2*b) : z=modelCantor a b := by
 apply mul_left_cancel₀ (by simp : (2:M)≠0)
 exact h.trans (modelCantor_equation a b).symm

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem exactCantorGraph_nat (z a b : Nat) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=cantor a b := by
 simp [exactCantorGraph, ZF192Support.Internal.cantor_nat]

lemma modelCantor_sum_le_double (a b : M) : 2*(a+b)≤2*modelCantor a b := by
 by_cases hs : a+b=0
 · rw [hs]; simp
 · have hp : 0<a+b := pos_iff_ne_zero.mpr hs
   have h1 : 1≤a+b := one_le_of_zero_lt _ hp
   have h2 : 2≤(a+b)+1 := by
     simpa only [one_add_one_eq_two] using (_root_.add_le_add h1 (_root_.le_refl (1:M)))
   calc
    2*(a+b) ≤ ((a+b)+1)*(a+b) := mul_le_mul_of_nonneg_right h2 (by simp)
    _ = (a+b)*((a+b)+1) := mul_comm _ _
    _ ≤ (a+b)*((a+b)+1)+2*b := by simp
    _ = 2*modelCantor a b := (modelCantor_equation a b).symm

lemma modelCantor_sum_le (a b : M) : a+b≤modelCantor a b :=
 (mul_le_mul_iff_right₀ (show (0 : M) < 2 by simp)).mp (modelCantor_sum_le_double a b)

lemma modelCantor_left_le (a b : M) : a≤modelCantor a b :=
 le_trans (by simp : a≤a+b) (modelCantor_sum_le a b)
lemma modelCantor_right_le (a b : M) : b≤modelCantor a b :=
 le_trans (by simp : b≤a+b) (modelCantor_sum_le a b)

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Pairing.CantorInverseLaws (from ZF192Support/Coding/Pairing/CantorInverseLaws.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance modelCantor_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelCantor (M := M)) exactCantorGraph := .mk (by
 intro v
 have hv : (v 0 :> ![v 1, v 2]) = v := (Matrix.fun_eq_vec_three v).symm
 change exactCantorGraph.val.Evalb v ↔ v 0=modelCantor (v 1) (v 2)
 simpa only [hv,modelCantor] using graphValue_spec exactCantorGraph exactCantorGraph_total (v 0) ![v 1,v 2])
instance modelCantor_definable : 𝚺ᴬ₁.DefinableFunction₂ (modelCantor (M := M)) := modelCantor_defined.to_definable

lemma modelCantor_zero : modelCantor (0:M) 0=0 := by
 symm
 apply modelCantor_unique
 simp

lemma modelCantor_next_diagonal (x b : M) :
 modelCantor x (b+1)=modelCantor (x+1) b+1 := by
 symm
 apply modelCantor_unique
 rw [mul_add,modelCantor_equation]
 ring

lemma modelCantor_next_axis (b : M) : modelCantor (b+1) 0=modelCantor 0 b+1 := by
 symm
 apply modelCantor_unique
 rw [mul_add,modelCantor_equation]
 ring

lemma modelCantor_surjective (n : M) : ∃ a b, modelCantor a b=n := by
 induction n using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true })
 case zero => exact ⟨0,0,modelCantor_zero⟩
 case succ n ih =>
   obtain ⟨a,b,h⟩ := ih
   by_cases ha : a=0
   · subst a
     exact ⟨b+1,0,by rw [modelCantor_next_axis,h]⟩
   · obtain ⟨x,hx⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr ha)
     subst a
     exact ⟨x,b+1,by rw [modelCantor_next_diagonal,h]⟩

lemma triangular_next (s : M) :
 (s+1)*((s+1)+1)=s*(s+1)+2*s+2 := by
 ring

lemma modelCantor_sum_lt (a b c d : M) (h : a+b<c+d) :
 modelCantor a b<modelCantor c d := by
 have hb : b≤a+b := by simp
 have hs : a+b+1≤c+d := succ_le_iff_lt.mpr h
 have hp : (a+b+1)*((a+b+1)+1)≤(c+d)*((c+d)+1) :=
   mul_le_mul hs (_root_.add_le_add hs (_root_.le_refl 1)) (by simp) (by simp)
 have hpair : 2*modelCantor a b<2*modelCantor c d := calc
   2*modelCantor a b = (a+b)*((a+b)+1)+2*b := modelCantor_equation a b
   _ ≤ (a+b)*((a+b)+1)+2*(a+b) := _root_.add_le_add (_root_.le_refl _) (mul_le_mul_of_nonneg_left hb (by simp))
   _ < (a+b)*((a+b)+1)+2*(a+b)+2 := by simp
   _ = (a+b+1)*((a+b+1)+1) := (triangular_next (a+b)).symm
   _ ≤ (c+d)*((c+d)+1) := hp
   _ ≤ (c+d)*((c+d)+1)+2*d := by simp
   _ = 2*modelCantor c d := (modelCantor_equation c d).symm
 exact lt_of_mul_lt_mul_left hpair (by simp)

lemma modelCantor_injective {a b c d : M} (h : modelCantor a b=modelCantor c d) :
 a=c ∧ b=d := by
 have hs : a+b=c+d :=
   le_antisymm
     (le_of_not_gt fun hlt => (modelCantor_sum_lt c d a b hlt).ne h.symm)
     (le_of_not_gt fun hlt => (modelCantor_sum_lt a b c d hlt).ne h)
 have he := congrArg (fun z:M => 2*z) h
 rw [modelCantor_equation,modelCantor_equation,←hs] at he
 have hb : b=d := mul_left_cancel₀ (by simp : (2:M)≠0) (add_left_cancel he)
 subst d
 exact ⟨add_right_cancel hs,rfl⟩

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Pairing.UnpairGraph (from ZF192Support/Coding/Pairing/UnpairGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open CCodeSoundness

def unpairLeftGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (exactCantorGraph ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))
def unpairRightGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (exactCantorGraph ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma unpairLeftGraph_eval (a n : M) : unpairLeftGraph.val.Evalb ![a,n] ↔ ∃ b,n=modelCantor a b := by
 simp [unpairLeftGraph,modelCantor_defined.iff]
lemma unpairRightGraph_eval (b n : M) : unpairRightGraph.val.Evalb ![b,n] ↔ ∃ a,n=modelCantor a b := by
 simp [unpairRightGraph,modelCantor_defined.iff]

lemma unpairLeftGraph_total : GraphTotalIn (M := M) unpairLeftGraph := by
 intro v
 rw [Matrix.fun_eq_vec_one v]
 obtain ⟨a,b,h⟩ := modelCantor_surjective (v 0)
 refine ⟨a,(unpairLeftGraph_eval a _).mpr ⟨b,h.symm⟩,?_⟩
 intro z hz
 obtain ⟨b',hb⟩ := (unpairLeftGraph_eval z _).mp hz
 exact (modelCantor_injective (hb.symm.trans h.symm)).1

lemma unpairRightGraph_total : GraphTotalIn (M := M) unpairRightGraph := by
 intro v
 rw [Matrix.fun_eq_vec_one v]
 obtain ⟨a,b,h⟩ := modelCantor_surjective (v 0)
 refine ⟨b,(unpairRightGraph_eval b _).mpr ⟨a,h.symm⟩,?_⟩
 intro z hz
 obtain ⟨a',ha⟩ := (unpairRightGraph_eval z _).mp hz
 exact (modelCantor_injective (ha.symm.trans h.symm)).2

noncomputable def modelUnpairLeft (n : M) : M := graphValue unpairLeftGraph unpairLeftGraph_total ![n]
noncomputable def modelUnpairRight (n : M) : M := graphValue unpairRightGraph unpairRightGraph_total ![n]

lemma modelUnpairLeft_pair (a b : M) : modelUnpairLeft (modelCantor a b)=a := by
 symm
 exact (graphValue_spec unpairLeftGraph unpairLeftGraph_total a ![modelCantor a b]).mp
   ((unpairLeftGraph_eval a _).mpr ⟨b,rfl⟩)
lemma modelUnpairRight_pair (a b : M) : modelUnpairRight (modelCantor a b)=b := by
 symm
 exact (graphValue_spec unpairRightGraph unpairRightGraph_total b ![modelCantor a b]).mp
   ((unpairRightGraph_eval b _).mpr ⟨a,rfl⟩)
lemma modelUnpair_reconstruct (n : M) : modelCantor (modelUnpairLeft n) (modelUnpairRight n)=n := by
 obtain ⟨a,b,h⟩ := modelCantor_surjective n
 rw [←h,modelUnpairLeft_pair,modelUnpairRight_pair]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelCantor_nat (a b : Nat) : modelCantor a b=cantor a b :=
 (exactCantorGraph_nat _ a b).mp (modelCantor_defined.iff.mpr rfl)

private lemma modelCantor_unpair_nat (n : Nat) :
 modelCantor (CCodeSoundness.unpair n).1 (CCodeSoundness.unpair n).2 = n := by
 rw [modelCantor_nat, unpair_spec]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelUnpairLeft_nat (n : Nat) : modelUnpairLeft n=(CCodeSoundness.unpair n).1 := by
 simpa only [modelCantor_unpair_nat] using
   modelUnpairLeft_pair (CCodeSoundness.unpair n).1 (CCodeSoundness.unpair n).2

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelUnpairRight_nat (n : Nat) : modelUnpairRight n=(CCodeSoundness.unpair n).2 := by
 simpa only [modelCantor_unpair_nat] using
   modelUnpairRight_pair (CCodeSoundness.unpair n).1 (CCodeSoundness.unpair n).2

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma unpairLeftGraph_nat (a n : Nat) : unpairLeftGraph.val.Evalb ![a,n] ↔ a=(CCodeSoundness.unpair n).1 := by
 have h := graphValue_spec unpairLeftGraph unpairLeftGraph_total a ![n]
 change unpairLeftGraph.val.Evalb ![a,n] ↔ a=modelUnpairLeft n at h
 simpa only [modelUnpairLeft_nat] using h
omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma unpairRightGraph_nat (b n : Nat) : unpairRightGraph.val.Evalb ![b,n] ↔ b=(CCodeSoundness.unpair n).2 := by
 have h := graphValue_spec unpairRightGraph unpairRightGraph_total b ![n]
 change unpairRightGraph.val.Evalb ![b,n] ↔ b=modelUnpairRight n at h
 simpa only [modelUnpairRight_nat] using h

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Arithmetic.UniformGraphSyntax (from ZF192Support/Coding/Arithmetic/UniformGraphSyntax.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Move a graph's bound arguments to free variables to assemble composition. -/
def freeGraph {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) : ArithmeticFormula (Fin (n+1)) :=
 Rew.bind (L := ℒₒᵣ) (&·) Empty.elim ▹ φ.val

lemma freeGraph_sigma {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) :
 ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (freeGraph φ) := φ.sigma_prop.rew _

def compositionFree {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) : ArithmeticFormula (Fin (m+1)) :=
 exsClosure ((Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (n+1)) ![] (&0 :> (#·)) ▹ freeGraph φ) ⋏
  Matrix.conj (fun i => Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m+1)) ![]
   (#i :> (&·.succ)) ▹ freeGraph (ψ i)))

def compositionGraph {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) : 𝚺ᴬ₁.Semisentence (m+1) :=
 .mkSigma (Rew.bind (L := ℒₒᵣ) (ξ₁ := Fin (m+1)) ![] (#·) ▹ compositionFree φ ψ) (by
  apply Bounding.Hierarchy.rew
  apply Bounding.Hierarchy.exsClosure
  simp [freeGraph_sigma])

variable {M : Type*} [ORingStructure M]

lemma compositionGraph_eval {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1)) (y : M) (v : Fin m → M) :
 (compositionGraph φ ψ).val.Evalb (y :> v) ↔
 ∃ w : Fin n → M, φ.val.Evalb (y :> w) ∧ ∀ i, (ψ i).val.Evalb (w i :> v) := by
 simp [compositionGraph,compositionFree,freeGraph,Semiformula.eval_rew,
   Matrix.empty_eq,Empty.eq_elim,Function.comp_def,Matrix.comp_vecCons']

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem compositionGraph_total {m n} (φ : 𝚺ᴬ₁.Semisentence (n+1))
 (ψ : Fin n → 𝚺ᴬ₁.Semisentence (m+1))
 (hφ : GraphTotalIn (M := M) φ) (hψ : ∀ i, GraphTotalIn (M := M) (ψ i)) :
 GraphTotalIn (M := M) (compositionGraph φ ψ) := by
 intro v
 choose w hw hwu using fun i => hψ i v
 obtain ⟨y,hy,hyu⟩ := hφ w
 refine ⟨y,(compositionGraph_eval φ ψ y v).mpr ⟨w,hy,hw⟩,?_⟩
 intro z hz
 obtain ⟨w',hz,hw'⟩ := (compositionGraph_eval φ ψ z v).mp hz
 have he : w'=w := funext (fun i => hwu i (w' i) (hw' i))
 subst w'
 exact hyu z hz
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Arithmetic.UnaryGraphComposition (from ZF192Support/Coding/Arithmetic/UnaryGraphComposition.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M]
lemma unaryCompositionGraph_eval (φ ψ : 𝚺ᴬ₁.Semisentence 2) (y x : M) :
 (compositionGraph φ (fun _ : Fin 1 => ψ)).val.Evalb ![y,x] ↔
 ∃z : M, φ.val.Evalb ![y,z] ∧ ψ.val.Evalb ![z,x] := by
 rw [compositionGraph_eval]
 constructor
 · rintro ⟨w,hy,hw⟩
   have hv : w=![w 0] := Matrix.fun_eq_vec_one w
   exact ⟨w 0,by rw [hv] at hy; exact hy,hw 0⟩
 · rintro ⟨z,hy,hz⟩
   refine ⟨![z],hy,?_⟩
   intro i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact hz
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.DecoderGraphs (from ZF192Support/Coding/Lists/DecoderGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def predecessorGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, Semiterm.numeral 0])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, Semiterm.numeral 0]))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1]), Semiterm.bvar 1])))))
def listHeadGraph : 𝚺ᴬ₁.Semisentence 2 := compositionGraph unpairLeftGraph (fun _ : Fin 1 => predecessorGraph)
def listTailGraph : 𝚺ᴬ₁.Semisentence 2 := compositionGraph unpairRightGraph (fun _ : Fin 1 => predecessorGraph)
def listConsGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((exactCantorGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])]))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma predecessorGraph_eval (p n : M) : predecessorGraph.val.Evalb ![p,n] ↔
 (n=0 ∧ p=0) ∨ (n≠0 ∧ p+1=n) := by simp [predecessorGraph]

lemma predecessorGraph_total : GraphTotalIn (M := M) predecessorGraph := by
 intro v
 rw [Matrix.fun_eq_vec_one v]
 by_cases hn : v 0=0
 · refine ⟨0,?_,?_⟩ <;> simp [predecessorGraph,hn]
 · obtain ⟨p,hp⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hn)
   refine ⟨p,?_,?_⟩
   · exact (predecessorGraph_eval _ _).mpr (Or.inr ⟨hn,hp.symm⟩)
   · intro q hq
     have hq' : q+1=v 0 := by simpa [predecessorGraph,hn] using hq
     exact add_right_cancel (hq'.trans hp)

noncomputable def modelListCons (a b : M) : M := modelCantor a b+1
noncomputable def modelPredecessor (n : M) : M := graphValue predecessorGraph predecessorGraph_total ![n]
noncomputable def modelListHead (n : M) : M := modelUnpairLeft (modelPredecessor n)
noncomputable def modelListTail (n : M) : M := modelUnpairRight (modelPredecessor n)

lemma predecessorGraph_value (p n : M) : predecessorGraph.val.Evalb ![p,n] ↔ p=modelPredecessor n :=
 graphValue_spec predecessorGraph predecessorGraph_total p ![n]

lemma modelPredecessor_succ (p : M) : modelPredecessor (p+1)=p := by
 symm
 apply (predecessorGraph_value _ _).mp
 exact (predecessorGraph_eval _ _).mpr (Or.inr ⟨ne_of_gt (by simp),rfl⟩)

lemma modelPredecessor_of_pos (n : M) (hn : 0<n) : modelPredecessor n+1=n := by
 have h := (predecessorGraph_eval (modelPredecessor n) n).mp ((predecessorGraph_value (modelPredecessor n) n).mpr rfl)
 rcases h with ⟨hz,_⟩|⟨_,hs⟩
 · exact False.elim ((ne_of_gt hn) hz)
 · exact hs

lemma listConsGraph_eval (n a b : M) : listConsGraph.val.Evalb ![n,a,b] ↔ n=modelListCons a b := by
 simp [listConsGraph,modelCantor_defined.iff,modelListCons]

lemma modelListHead_cons (a b : M) : modelListHead (modelListCons a b)=a := by
 simp only [modelListHead,modelListCons,modelPredecessor_succ,modelUnpairLeft_pair]
lemma modelListTail_cons (a b : M) : modelListTail (modelListCons a b)=b := by
 simp only [modelListTail,modelListCons,modelPredecessor_succ,modelUnpairRight_pair]

lemma modelList_reconstruct (n : M) (hn : 0<n) : modelListCons (modelListHead n) (modelListTail n)=n := by
 rw [modelListCons,modelListHead,modelListTail,modelUnpair_reconstruct,modelPredecessor_of_pos n hn]

lemma modelListHead_lt (n : M) (hn : 0<n) : modelListHead n<n := by
 have h := modelCantor_left_le (modelListHead n) (modelListTail n)
 have hr : modelCantor (modelListHead n) (modelListTail n)+1=n := modelList_reconstruct n hn
 exact lt_of_le_of_lt h (lt_of_lt_of_eq (lt_add_one _) hr)
lemma modelListTail_lt (n : M) (hn : 0<n) : modelListTail n<n := by
 have h := modelCantor_right_le (modelListHead n) (modelListTail n)
 have hr : modelCantor (modelListHead n) (modelListTail n)+1=n := modelList_reconstruct n hn
 exact lt_of_le_of_lt h (lt_of_lt_of_eq (lt_add_one _) hr)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma predecessorGraph_nat (p n : Nat) : predecessorGraph.val.Evalb ![p,n] ↔ p=n-1 := by
 rw [predecessorGraph_eval]
 change ((n=0 ∧ p=0) ∨ (n≠0 ∧ p+1=n)) ↔ p=n-1
 omega

lemma listHeadGraph_eval (a n : M) : listHeadGraph.val.Evalb ![a,n] ↔ a=modelListHead n := by
 rw [listHeadGraph,unaryCompositionGraph_eval]
 simp only [graphValue_spec unpairLeftGraph unpairLeftGraph_total,predecessorGraph_value]
 simp [modelListHead,modelUnpairLeft]

lemma listTailGraph_eval (b n : M) : listTailGraph.val.Evalb ![b,n] ↔ b=modelListTail n := by
 rw [listTailGraph,unaryCompositionGraph_eval]
 simp only [graphValue_spec unpairRightGraph unpairRightGraph_total,predecessorGraph_value]
 simp [modelListTail,modelUnpairRight]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelPredecessor_nat (n : Nat) : modelPredecessor n=n-1 :=
 (predecessorGraph_nat _ _).mp ((predecessorGraph_value _ _).mpr rfl)

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelListHead_nat (n : Nat) : modelListHead n=(CCodeSoundness.unpair (n-1)).1 := by
 rw [modelListHead,modelPredecessor_nat,modelUnpairLeft_nat]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelListTail_nat (n : Nat) : modelListTail n=(CCodeSoundness.unpair (n-1)).2 := by
 rw [modelListTail,modelPredecessor_nat,modelUnpairRight_nat]

lemma ruleCons_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelListCons (M:=M)) listConsGraph := .mk (by
 intro v; simp [listConsGraph,modelCantor_defined.iff,modelListCons])

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.TailIteration (from ZF192Support/Coding/Lists/TailIteration.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleTail_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelListTail (M:=M)) listTailGraph := .mk (by
 intro v
 rw [Matrix.fun_eq_vec_two v]; exact listTailGraph_eval _ _)
def tailIterationBlueprint : PR.Blueprint 1 where
 zero := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 1])
 succ := .mkSigma (listTailGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))
noncomputable def tailIterationConstruction : PR.Construction M tailIterationBlueprint where
 zero := fun v => v 0
 succ := fun _ _ z => modelListTail z
 zero_defined := .mk (by intro v; simp [tailIterationBlueprint])
 succ_defined := .mk (by intro v; simp [tailIterationBlueprint,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',ruleTail_defined.iff])
noncomputable def modelTailIter (k n : M) : M := tailIterationConstruction.result ![n] k
def tailIterationGraph : 𝚺ᴬ₁.Semisentence 3 := tailIterationBlueprint.resultDef
lemma tailIterationGraph_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelTailIter (M:=M)) tailIterationGraph := .mk (by
 intro v
 rw [Matrix.fun_eq_vec_three v]
 exact tailIterationConstruction.result_defined_iff _)
lemma modelTailIter_zero (n : M) : modelTailIter 0 n=n := tailIterationConstruction.result_zero ![n]
lemma modelTailIter_succ (k n : M) : modelTailIter (k+1) n=modelListTail (modelTailIter k n) :=
 tailIterationConstruction.result_succ ![n] k
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Histories.TraceFormula (from ZF192Support/Coding/Histories/TraceFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma ruleHead_defined : 𝚺ᴬ₁.DefinedFunction₁ (modelListHead (M:=M)) listHeadGraph := .mk (by
 intro v
 rw [Matrix.fun_eq_vec_two v]; exact listHeadGraph_eval _ _)
/-- Bounded universal closure of a positive Sigma1 relation; no truth-indicator. -/
def traceFormula (rel : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge ((tailIterationGraph ⇜ (Semiterm.numeral 0 :> (Semiterm.bvar 0 :> (Semiterm.bvar 0 :> ![]))))) ((Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((tailIterationGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])) ((∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((listHeadGraph ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![])))) ((listTailGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))))) ((rel ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))))))))))))
def modelTrace (rel : M → M → Prop) (n : M) : Prop := modelTailIter n n=0 ∧
 ∀ k<n, modelTailIter k n=0 ∨ rel (modelListHead (modelTailIter k n)) (modelListTail (modelTailIter k n))
lemma traceFormula_defined (rel : 𝚺ᴬ₁.Semisentence 2) (R : M → M → Prop) (hR : 𝚺ᴬ₁.DefinedRel R rel) :
 𝚺ᴬ₁.DefinedPred (modelTrace R) (traceFormula rel) := .mk (by
 intro v
 simp [traceFormula,modelTrace,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,
 tailIterationGraph_defined.iff,ruleHead_defined.iff,ruleTail_defined.iff,hR.iff,eq_comm])
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ZF192Support.Coding.Lists.TailIterationLaws (from ZF192Support/Coding/Lists/TailIterationLaws.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
instance modelTailIter_definable : 𝚺ᴬ₁-Function₂ (modelTailIter (M:=M)) := tailIterationGraph_defined.to_definable
instance modelListTail_definable : 𝚺ᴬ₁-Function₁ (modelListTail (M:=M)) := ruleTail_defined.to_definable
lemma modelListTail_zero : modelListTail (0:M)=0 := by
 have hp : modelPredecessor (0:M)=0 := by
  symm
  apply (predecessorGraph_value _ _).mp
  exact (predecessorGraph_eval _ _).mpr (Or.inl ⟨rfl,rfl⟩)
 rw [modelListTail,hp,←modelCantor_zero,modelUnpairRight_pair]
 exact modelCantor_zero.symm

lemma modelTailIter_at_zero (k : M) : modelTailIter k (0:M)=0 := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true })
 case zero => exact modelTailIter_zero 0
 case succ k ih => rw [modelTailIter_succ,ih,modelListTail_zero]
lemma modelTailIter_commute (k n : M) : modelTailIter k (modelListTail n)=modelTailIter (k+1) n := by
 induction k using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true })
 case zero => rw [modelTailIter_zero,modelTailIter_succ,modelTailIter_zero]
 case succ k ih => rw [modelTailIter_succ,ih,modelTailIter_succ (k+1)]
lemma modelTailIter_stops (k n : M) (hn:n≤k) : modelTailIter k n=0 := by
 have hh : ∀k : M, ∀n≤k, modelTailIter k n=0 := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case zero =>
   intro n hn
   have hz:n=0 := le_antisymm hn (by simp)
   rw [hz,modelTailIter_zero]
  case succ k ih =>
   intro n hn
   by_cases hz:n=0
   · rw [hz,modelTailIter_at_zero]
   · rw [←modelTailIter_commute]
     apply ih
     have hlt := modelListTail_lt n (pos_iff_ne_zero.mpr hz)
     exact lt_succ_iff_le.mp (lt_of_lt_of_le hlt hn)
 exact hh k n hn
end ZFR.ArithmeticRepresentation
end


