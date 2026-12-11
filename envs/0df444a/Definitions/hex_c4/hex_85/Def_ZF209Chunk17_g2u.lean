-- Prove2me | Definitions.hex_c4.hex_85.Def_ZF209Chunk17_g2u
-- name    : ZF209Chunk17_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:11:52.725961+00:00
-- url     : https://prove2.me/theorems/c4855e08-67e3-5f47-962c-95cfee58656e
-- title:
--   ZF209Chunk17_g2u
-- statement:
--   ZF209Chunk17_g2u is a chunk in the ZF209 development, following the published ZF209Chunk16_g2u chunk. It continues the ZF209 argument, importing only that published predecessor chunk.

module

public import Definitions.hex_23.hex_21.Def_ZF209Chunk16_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: NumericSource (from ProofSources/NumericSource.lean) -/
section
namespace ZFR
open C209Soundness

theorem sourceUnpair_pair (a b : Nat) : unpair (cantor a b) = (a,b) := by
 have h := cantor_injective (unpair_spec (cantor a b))
 exact Prod.ext h.1 h.2

/-- Independent total decoding of the exact Peano cons-list coding. -/
def decodeSourceList (n : Nat) : List Nat :=
 if h : n = 0 then [] else
 let p := unpair (n-1)
 p.1 :: decodeSourceList p.2
termination_by n
decreasing_by
 have hh := unpair_right_le (n-1)
 omega

theorem decodeSourceList_zero : decodeSourceList 0 = [] := by
 rw [decodeSourceList]; simp

theorem decodeSourceList_cons (a b : Nat) :
 decodeSourceList (cantor a b + 1) = a :: decodeSourceList b := by
 rw [decodeSourceList]
 simp [sourceUnpair_pair]

theorem decodeSourceList_encode {α : Type} (f : α → Nat) (xs : List α) :
 decodeSourceList (encodeList f xs) = xs.map f := by
 induction xs with
 | nil => exact decodeSourceList_zero
 | cons x xs ih => simpa only [encodeList, decodeSourceList_cons, List.map_cons, ih]

def sourceMember (a l : Nat) : Prop := a ∈ decodeSourceList l

theorem sourceMember_encode_iff {α : Type} {f : α → Nat} (hf : Function.Injective f) (x : α) (xs : List α) :
 sourceMember (f x) (encodeList f xs) ↔ x ∈ xs := by
 simp only [sourceMember, decodeSourceList_encode, List.mem_map]
 constructor
 · rintro ⟨y,hy,he⟩
   have hxy := hf he
   subst y
   exact hy
 · intro hx; exact ⟨x,hx,rfl⟩

/-- Exact sfAllowed/sfWf recursion, independently defined on all natural codes.
The predecessor bounds in MM0's sfPrevious are automatic from n/8<n. -/
def sourceWf (n : Nat) : Prop :=
 if h : n = 0 then True else
 let t := n % 8
 let p := unpair (n / 8)
 (t = 1 ∨ t = 2) ∨
 ((t = 3 ∨ t = 4 ∨ t = 5) ∧ sourceWf p.1 ∧ sourceWf p.2) ∨
 ((t = 6 ∨ t = 7) ∧ p.2 = 0 ∧ sourceWf p.1)
termination_by n
decreasing_by
 all_goals
   have hq : n/8 < n := Nat.div_lt_self (by omega) (by omega)
   have ha := unpair_left_le (n/8)
   have hb := unpair_right_le (n/8)
   omega

theorem sourceWf_zero : sourceWf 0 := by rw [sourceWf]; trivial

theorem sourceWf_node (t a b : Nat) (ht : t < 8) (hp : 0 < t) :
 sourceWf (sourceNode t a b) ↔
 (t = 1 ∨ t = 2) ∨
 ((t = 3 ∨ t = 4 ∨ t = 5) ∧ sourceWf a ∧ sourceWf b) ∨
 ((t = 6 ∨ t = 7) ∧ b = 0 ∧ sourceWf a) := by
 rw [sourceWf]
 simp only [sourceNode_ne_zero hp, dite_false, sourceNode_tag ht,
   sourceNode_payload ht, sourceUnpair_pair, Prod.fst, Prod.snd]

theorem sourceWf_encodeFormula (a : Formula) : sourceWf (encodeFormula a) := by
 induction a <;> simp only [encodeFormula]
 · exact sourceWf_zero
 all_goals rw [sourceWf_node _ _ _ (by decide) (by decide)]
 all_goals simp_all

def sourceContextWf (Γ : Nat) := ∀ a, sourceMember a Γ → sourceWf a

def sourceContextSub (Γ Δ : Nat) := ∀ a, sourceMember a Γ → sourceMember a Δ

theorem sourceContextWf_encode (Γ : Context) : sourceContextWf (encodeContext Γ) := by
 intro a ha
 simp only [sourceMember, encodeContext, decodeSourceList_encode, List.mem_map] at ha
 obtain ⟨b,_,rfl⟩ := ha
 exact sourceWf_encodeFormula b

theorem sourceContextSub_encode_iff (Γ Δ : Context) :
 sourceContextSub (encodeContext Γ) (encodeContext Δ) ↔ ContextSub Γ Δ := by
 constructor
 · intro h a ha
   exact (sourceMember_encode_iff encodeFormula_injective a Δ).mp
     (h _ ((sourceMember_encode_iff encodeFormula_injective a Γ).mpr ha))
 · intro h a ha
   simp only [sourceMember, encodeContext, decodeSourceList_encode, List.mem_map] at ha ⊢
   obtain ⟨b,hb,rfl⟩ := ha
   exact ⟨b,h b hb,rfl⟩

/-- Exact source_contexts.mm0 row guard, independent of typed rows. -/
def sourceRowWf (r : Nat) : Prop :=
 let p := unpair r
 let q := unpair p.2
 if p.1 = 0 then sourceContextWf q.1 ∧ sourceWf q.2
 else p.1 = 1 ∧ sourceContextWf q.1 ∧
   sourceWf (unpair q.2).1 ∧ sourceWf (unpair (unpair q.2).2).1 ∧
   sourceWf (unpair (unpair q.2).2).2

theorem sourceRowWf_encode (r : Row) : sourceRowWf (encodeRow r) := by
 cases r <;> simp only [encodeRow, sourceRowWf, sourceUnpair_pair, Prod.fst, Prod.snd]
 all_goals simp [sourceContextWf_encode, sourceWf_encodeFormula]

end ZFR
end

section
/-! unit: ExactCantorGraph (from ProofSources/ExactCantorGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open C209Soundness

def exactCantorGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.numeral 1)])]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 2)])])])

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Induction over arbitrary MODEL elements, not the standard natural numbers. -/
lemma successorProduct_even (s : M) : ∃ h : M, 2*h=s*(s+1) := by
 induction s using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => exact ⟨0,by simp⟩
 case succ s ih =>
   obtain ⟨h,hh⟩ := ih
   refine ⟨h+(s+1),?_⟩
   rw [mul_add,hh]
   simp only [←one_add_one_eq_two,mul_add,add_mul,mul_one,one_mul]
   ac_rfl

lemma exactCantorGraph_total : GraphTotalIn (M := M) exactCantorGraph := by
 intro v
 obtain ⟨h,hh⟩ := successorProduct_even (v 0+v 1)
 refine ⟨h+v 1,?_,?_⟩
 · simp [exactCantorGraph,mul_add,hh]
 · intro y hy
   have he : 2*y=(v 0+v 1)*((v 0+v 1)+1)+2*v 1 := by
     simpa [exactCantorGraph] using hy
   have he' : 2*y=2*(h+v 1) := by rw [mul_add,hh]; exact he
   exact mul_left_cancel₀ (by simp : (2:M)≠0) he'

noncomputable def modelCantor (a b : M) : M := graphValue exactCantorGraph exactCantorGraph_total ![a,b]

lemma modelCantor_equation (a b : M) :
 2*modelCantor a b=(a+b)*((a+b)+1)+2*b := by
 have h := (graphValue_spec exactCantorGraph exactCantorGraph_total (modelCantor a b) ![a,b]).mpr rfl
 simpa [exactCantorGraph] using h

lemma modelCantor_unique (a b z : M) (h : 2*z=(a+b)*((a+b)+1)+2*b) : z=modelCantor a b := by
 apply mul_left_cancel₀ (by simp : (2:M)≠0)
 exact h.trans (modelCantor_equation a b).symm

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem exactCantorGraph_nat (z a b : Nat) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=cantor a b := by
 let s := a+b
 have hr : s%2=0 ∨ s%2=1 := by omega
 have hm : (s*(s+1))%2=0 := by
   rcases hr with h|h <;> simp [Nat.mul_mod,Nat.add_mod,h]
 have he := Nat.mod_add_div (s*(s+1)) 2
 simp only [hm,Nat.zero_add] at he
 simp only [exactCantorGraph]
 change 2*z=(a+b)*((a+b)+1)+2*b ↔ z=cantor a b
 unfold cantor
 dsimp [s] at he
 omega

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ModelApplicationCertificates (from ProofSources/ModelApplicationCertificates.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
open ZFR.ArithmeticRepresentation

def pairMembershipFormula (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 2 :=
 ∃¹ ((Rew.bind (L := ℒₒᵣ) ![#0,#2,#1] Empty.elim ▹ exactCantorGraph.val) ⋏
      (Rew.bind (L := ℒₒᵣ) ![#0] Semiterm.fvar ▹ φ))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma pairMembership_eval (φ : ArithmeticSemiformula Nat 1) (e : Nat → M) (y x : M) :
 (pairMembershipFormula φ).Eval ![y,x] e ↔ φ.Eval ![modelCantor x y] e := by
 have hc (p : M) : exactCantorGraph.val.Evalb ![p,x,y] ↔ p=modelCantor x y := by
   exact graphValue_spec exactCantorGraph exactCantorGraph_total p ![x,y]
 simp only [pairMembershipFormula,Semiformula.eval_ex]
 simp [Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons']

 have he (p : M) : (fun x₂ : Empty => Semiterm.val (L := ℒₒᵣ) ![p,y,x] e x₂.elim) = (Empty.elim : Empty → M) := by funext z; exact z.elim
 simp only [he]
 have hv (p : M) : (fun _ : Fin 1 => p) = ![p] := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
 simp only [hv]
 change (∃p, exactCantorGraph.val.Evalb ![p,x,y] ∧ φ.Eval ![p] e) ↔ _
 simp only [hc]
 constructor
 · rintro ⟨p,rfl,h⟩; exact h
 · intro h; exact ⟨modelCantor x y,rfl,h⟩

/-- Graph-application pattern of t84, using exact model Cantor pairing.
This does not assert transport of the original t63 division/description code. -/
noncomputable def modelApply (A : M → Prop) (x : M) : M :=
 the (fun y => A (modelCantor x y))

def FormulaCertificate.pairMembership {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v => A (v 0))) :
 FormulaCertificate e 2 (fun v => A (modelCantor (v 1) (v 0))) where
 formula := pairMembershipFormula a.formula
 correct := by
   intro v
   have hv : ![v 0,v 1]=v := by funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
   rw [←hv]
   rw [pairMembership_eval]
   exact a.correct ![modelCantor (v 1) (v 0)]

def FormulaCertificate.application {e : Nat → M} {A : M → Prop}
 (a : FormulaCertificate e 1 (fun v => A (v 0))) :
 FunctionGraphCertificate e 1 (fun v => modelApply A (v 0)) :=
 FunctionGraphCertificate.ofDescription a.pairMembership

end ZF209.MM0ModelPeano
end

section
/-! unit: ModelMM0BetaMembership (from ProofSources/ModelMM0BetaMembership.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano

/-- Literal t109 membership after exposing the two decoded components b,c.
This is divisibility-based finite graph coding, not ordinary beta remainders. -/
def mm0BetaMembershipFormula : ArithmeticSemiformula Nat 3 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 1)])) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), (Semiterm.bvar 3)])))) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.numeral 1), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])])]), (Semiterm.bvar 3)]))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def mm0BetaMembership (b c k : M) : Prop :=
 (0<b ∧ 0<c) ∧ ((∀ j, (0<j ∧ j≤k) → ∃q,q*j=b) ∧
 ∃q,q*(1+b*(k+1))=c)

lemma mm0BetaMembership_eval (e : Nat → M) (k b c : M) :
 mm0BetaMembershipFormula.Eval ![k,b,c] e ↔ mm0BetaMembership b c k := by
 simp [mm0BetaMembershipFormula,mm0BetaMembership]

end ZF209.MM0ModelPeano
end

section
/-! unit: ModelPsetInductionCertificate (from ProofSources/ModelPsetInductionCertificate.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.MM0ModelPeano
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Context order k,c,n; free parameter0 is the common multiple b. -/
def psetBetaAt : ArithmeticSemiformula Nat 3 :=
 Rew.bind (L := ℒₒᵣ) ![#0,&0,#1] Semiterm.fvar ▹ mm0BetaMembershipFormula
lemma psetBetaAt_eval (e : Nat → M) (v : Fin 3 → M) :
 psetBetaAt.Eval v e ↔ mm0BetaMembership (e 0) (v 1) (v 0) := by
 rw [psetBetaAt,Semiformula.eval_rew]
 have hb : Semiterm.val v e ∘ (Rew.bind (L := ℒₒᵣ) ![#0,&0,#1] Semiterm.fvar) ∘ Semiterm.bvar = ![v 0,e 0,v 1] := by
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i
 have hf : Semiterm.val v e ∘ (Rew.bind (L := ℒₒᵣ) ![#0,&0,#1] Semiterm.fvar) ∘ Semiterm.fvar = e := by
  funext i; rfl
 rw [hb,hf]
 exact mm0BetaMembership_eval e (v 0) (e 0) (v 1)
/-- Actual formalism only: existence of the finite coding witness is not assumed. -/
def psetInductionFormula (φ : ArithmeticSemiformula Nat 1) : ArithmeticSemiformula Nat 1 :=
 ∃¹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)]) ⋏ (∀¹ (psetBetaAt 🡘 ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) ⋏ selectUnary 0 φ))))
def FormulaCertificate.psetInduction {e : Nat → M} {P : M → Prop}
 (p : FormulaCertificate e 1 (fun v => P (v 0))) :
 FormulaCertificate e 1 (fun v => ∃c,0<c ∧ ∀k,
   mm0BetaMembership (e 0) c k ↔ k<v 0 ∧ P k) where
 formula := psetInductionFormula p.formula
 correct := by
  intro v
  simp [psetInductionFormula,psetBetaAt_eval,selectUnary_eval,←p.correct]
/-- Free parameters0=b and1=ambient bound; this is just the actual antecedent formalism. -/
def psetAntecedentFormula : ArithmeticSemiformula Nat 1 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.fvar 0)]) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.fvar 1)])) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]), (Semiterm.fvar 0)])))))
def psetAntecedent_certificate (e : Nat → M) :
 FormulaCertificate e 1 (fun _ => 0<e 0 ∧ ∀j,(0<j ∧ j≤e 1) → ∃q,q*j=e 0) where
 formula := psetAntecedentFormula
 correct := by intro v; simp [psetAntecedentFormula]
end ZF209.MM0ModelPeano
end

section
/-! unit: ExactCantorInverseLaws (from ProofSources/ExactCantorInverseLaws.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance modelCantor_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelCantor (M := M)) exactCantorGraph := .mk (by
 intro v
 have hv : (v 0 :> ![v 1,v 2])=v := by
   funext i
   refine Fin.cases ?_ (fun j=>?_) i
   · rfl
   · refine Fin.cases ?_ (fun j=>?_) j
     · rfl
     · refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
       rfl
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
 simp only [mul_add,add_mul,mul_one,one_mul]
 ac_rfl

lemma modelCantor_next_axis (b : M) : modelCantor (b+1) 0=modelCantor 0 b+1 := by
 symm
 apply modelCantor_unique
 rw [mul_add,modelCantor_equation]
 simp only [zero_add,add_zero,mul_zero,zero_mul,mul_one,one_mul,
   ←one_add_one_eq_two,mul_add,add_mul,mul_one,one_mul]
 ac_rfl

lemma modelCantor_surjective (n : M) : ∃ a b, modelCantor a b=n := by
 induction n using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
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
 simp only [←one_add_one_eq_two,mul_add,add_mul,mul_one,one_mul]
 ac_rfl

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
 by_contra hn
 have hle := _root_.not_lt.mp hn
 have hh := mul_le_mul_of_nonneg_left hle (by simp : (0:M)≤2)
 exact (_root_.not_lt_of_ge hh) hpair

lemma modelCantor_injective {a b c d : M} (h : modelCantor a b=modelCantor c d) :
 a=c ∧ b=d := by
 have hs : a+b=c+d := by
   rcases lt_trichotomy (a+b) (c+d) with hl|he|hr
   · have hh := modelCantor_sum_lt a b c d hl
     rw [h] at hh
     exact False.elim (_root_.lt_irrefl _ hh)
   · exact he
   · have hh := modelCantor_sum_lt c d a b hr
     rw [h] at hh
     exact False.elim (_root_.lt_irrefl _ hh)
 have he := congrArg (fun z:M => 2*z) h
 rw [modelCantor_equation,modelCantor_equation,←hs] at he
 have hb : b=d := mul_left_cancel₀ (by simp : (2:M)≠0) (add_left_cancel he)
 subst d
 exact ⟨add_right_cancel hs,rfl⟩

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactUnpairGraph (from ProofSources/ExactUnpairGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
open C209Soundness

def unpairLeftGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (exactCantorGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))
def unpairRightGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (exactCantorGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma unpairLeftGraph_eval (a n : M) : unpairLeftGraph.val.Evalb ![a,n] ↔ ∃ b,n=modelCantor a b := by
 simp [unpairLeftGraph,modelCantor_defined.iff]
lemma unpairRightGraph_eval (b n : M) : unpairRightGraph.val.Evalb ![b,n] ↔ ∃ a,n=modelCantor a b := by
 simp [unpairRightGraph,modelCantor_defined.iff]

lemma unpairLeftGraph_total : GraphTotalIn (M := M) unpairLeftGraph := by
 intro v
 have hv : v=![v 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]
 obtain ⟨a,b,h⟩ := modelCantor_surjective (v 0)
 refine ⟨a,(unpairLeftGraph_eval a _).mpr ⟨b,h.symm⟩,?_⟩
 intro z hz
 obtain ⟨b',hb⟩ := (unpairLeftGraph_eval z _).mp hz
 exact (modelCantor_injective (hb.symm.trans h.symm)).1

lemma unpairRightGraph_total : GraphTotalIn (M := M) unpairRightGraph := by
 intro v
 have hv : v=![v 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]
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

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelUnpairLeft_nat (n : Nat) : modelUnpairLeft n=(C209Soundness.unpair n).1 := by
 have h : modelCantor (C209Soundness.unpair n).1 (C209Soundness.unpair n).2=n := by rw [modelCantor_nat]; exact C209Soundness.unpair_spec n
 rw [←h,modelUnpairLeft_pair,h]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma modelUnpairRight_nat (n : Nat) : modelUnpairRight n=(C209Soundness.unpair n).2 := by
 have h : modelCantor (C209Soundness.unpair n).1 (C209Soundness.unpair n).2=n := by rw [modelCantor_nat]; exact C209Soundness.unpair_spec n
 rw [←h,modelUnpairRight_pair,h]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma unpairLeftGraph_nat (a n : Nat) : unpairLeftGraph.val.Evalb ![a,n] ↔ a=(C209Soundness.unpair n).1 := by
 have h := graphValue_spec unpairLeftGraph unpairLeftGraph_total a ![n]
 change unpairLeftGraph.val.Evalb ![a,n] ↔ a=modelUnpairLeft n at h
 simpa only [modelUnpairLeft_nat] using h
omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma unpairRightGraph_nat (b n : Nat) : unpairRightGraph.val.Evalb ![b,n] ↔ b=(C209Soundness.unpair n).2 := by
 have h := graphValue_spec unpairRightGraph unpairRightGraph_total b ![n]
 change unpairRightGraph.val.Evalb ![b,n] ↔ b=modelUnpairRight n at h
 simpa only [modelUnpairRight_nat] using h

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceNodeGraph (from ProofSources/ExactSourceNodeGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def sourceNodeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 8), (Semiterm.bvar 0)]), (Semiterm.bvar 2)])])))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceNode (t a b : M) : M := 8*modelCantor a b+t

lemma sourceNodeGraph_eval (y t a b : M) :
 sourceNodeGraph.val.Evalb ![y,t,a,b] ↔ y=modelSourceNode t a b := by
 simp [sourceNodeGraph,modelCantor_defined.iff,modelSourceNode,numeral_eq_natCast]

lemma radix8_sum_lt (q r t u : M) (ht : t<8) (hqr : q<r) :
 8*q+t<8*r+u := by
 have hs : q+1≤r := succ_le_iff_lt.mpr hqr
 calc
  8*q+t < 8*q+8 := by simpa [add_comm] using (_root_.add_lt_add_left ht (8*q))
  _ = 8*(q+1) := by rw [mul_add,mul_one]
  _ ≤ 8*r := mul_le_mul_of_nonneg_left hs (by simp)
  _ ≤ 8*r+u := by simp

lemma radix8_unique (q r t u : M) (ht : t<8) (hu : u<8)
 (h : 8*q+t=8*r+u) : q=r ∧ t=u := by
 have hq : q=r := by
  rcases lt_trichotomy q r with hl|he|hr
  · have hh := radix8_sum_lt q r t u ht hl
    rw [h] at hh
    exact False.elim (_root_.lt_irrefl _ hh)
  · exact he
  · have hh := radix8_sum_lt r q u t hu hr
    rw [h] at hh
    exact False.elim (_root_.lt_irrefl _ hh)
 refine ⟨hq,?_⟩
 rw [hq] at h
 exact add_left_cancel h

lemma modelSourceNode_injective (t a b u c d : M) (ht : t<8) (hu : u<8)
 (h : modelSourceNode t a b=modelSourceNode u c d) : t=u ∧ a=c ∧ b=d := by
 have hh := radix8_unique (modelCantor a b) (modelCantor c d) t u ht hu h
 exact ⟨hh.2,modelCantor_injective hh.1⟩

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceNodeDecomposition (from ProofSources/ExactSourceNodeDecomposition.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma radix8_exists (n : M) : ∃q t : M,t<8 ∧ n=8*q+t := by
 induction n using ISigma1.sigma1_succ_induction
 · aesop (config := { terminal := true }) (rule_sets := [Definability])
 case zero => exact ⟨0,0,by change (0:M)<(7:M)+1; exact lt_of_le_of_lt (by simp) (lt_add_one (7:M)),by simp⟩
 case succ n ih =>
  obtain ⟨q,t,ht,hn⟩ := ih
  have hle : t+1≤8 := succ_le_iff_lt.mpr ht
  rcases lt_or_eq_of_le hle with hlt|he
  · refine ⟨q,t+1,hlt,?_⟩
    rw [hn,add_assoc]
  · refine ⟨q+1,0,by change (0:M)<(7:M)+1; exact lt_of_le_of_lt (by simp) (lt_add_one (7:M)),?_⟩
    rw [hn,add_assoc,he,mul_add,mul_one,add_zero]

lemma modelSourceNode_surjective (n : M) :
 ∃t a b : M,t<8 ∧ n=modelSourceNode t a b := by
 obtain ⟨q,t,ht,hn⟩ := radix8_exists n
 obtain ⟨a,b,hp⟩ := modelCantor_surjective q
 exact ⟨t,a,b,ht,by rw [modelSourceNode,hp];exact hn⟩

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactRadix8Graphs (from ProofSources/ExactRadix8Graphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def radix8QuotientGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.numeral 8)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 8), (Semiterm.bvar 1)]), (Semiterm.bvar 0)])])))
def radix8ResidueGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.numeral 8)]) (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 8), (Semiterm.bvar 0)]), (Semiterm.bvar 1)])])))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
lemma radix8QuotientGraph_eval (q n : M) :
 radix8QuotientGraph.val.Evalb ![q,n] ↔ ∃t : M,t<8 ∧ n=8*q+t := by
 simp [radix8QuotientGraph,numeral_eq_natCast]
lemma radix8ResidueGraph_eval (t n : M) :
 radix8ResidueGraph.val.Evalb ![t,n] ↔ t<8 ∧ ∃q : M,n=8*q+t := by
 simp [radix8ResidueGraph,numeral_eq_natCast]

lemma radix8QuotientGraph_total : GraphTotalIn (M := M) radix8QuotientGraph := by
 intro v
 have hv : v=![v 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]
 obtain ⟨q,t,ht,hn⟩ := radix8_exists (v 0)
 refine ⟨q,(radix8QuotientGraph_eval _ _).mpr ⟨t,ht,hn⟩,?_⟩
 intro q' hq'
 obtain ⟨t',ht',hn'⟩ := (radix8QuotientGraph_eval _ _).mp hq'
 exact (radix8_unique q' q t' t ht' ht (hn'.symm.trans hn)).1

lemma radix8ResidueGraph_total : GraphTotalIn (M := M) radix8ResidueGraph := by
 intro v
 have hv : v=![v 0] := by funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
 rw [hv]
 obtain ⟨q,t,ht,hn⟩ := radix8_exists (v 0)
 refine ⟨t,(radix8ResidueGraph_eval _ _).mpr ⟨ht,q,hn⟩,?_⟩
 intro t' ht'
 obtain ⟨hlt',q',hn'⟩ := (radix8ResidueGraph_eval _ _).mp ht'
 exact (radix8_unique q' q t' t hlt' ht (hn'.symm.trans hn)).2

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma radix8QuotientGraph_nat (q n : Nat) :
 radix8QuotientGraph.val.Evalb ![q,n] ↔ q=n/8 := by
 rw [radix8QuotientGraph_eval]
 change (∃t : Nat,t<8 ∧ n=8*q+t) ↔ q=n/8
 constructor
 · rintro ⟨t,ht,hn⟩; omega
 · intro h; exact ⟨n%8,by omega,by omega⟩

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma radix8ResidueGraph_nat (t n : Nat) :
 radix8ResidueGraph.val.Evalb ![t,n] ↔ t=n%8 := by
 rw [radix8ResidueGraph_eval]
 change (t<8 ∧ ∃q : Nat,n=8*q+t) ↔ t=n%8
 constructor
 · rintro ⟨ht,q,hn⟩; omega
 · intro h; exact ⟨by omega,n/8,by omega⟩

end ZFR.ArithmeticRepresentation
end


