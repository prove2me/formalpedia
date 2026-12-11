-- Prove2me | Definitions.hex_b3.hex_c1.Def_ZF209Chunk24_g2u
-- name    : ZF209Chunk24_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:34:02.109483+00:00
-- url     : https://prove2.me/theorems/b3c13990-ce4a-51dc-aeed-adf32763a1cd
-- title:
--   ZF209Chunk24_g2u
-- statement:
--   ZF209Chunk24_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk23_g2u chunk. It continues the predecessor argument in the cont-26 sequence (numeric rules, traces, exact source derivation and schema index graphs).

module

public import Definitions.hex_de.hex_01.Def_ZF209Chunk23_g2u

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
/-! unit: NumericRules (from ProofSources/NumericRules.lean) -/
section
namespace ZFR
open C209Soundness

def sourceCons (a l : Nat) := cantor a l + 1
def sourceSequent (g a : Nat) := cantor 0 (cantor g a)
def sourceBranches (g a b c : Nat) := cantor 1 (cantor g (cantor a (cantor b c)))

/-- Exact Peano-list map of sfShift 0, not a typed encode-image definition. -/
def sourceContextShift (g : Nat) := encodeList (sourceShift 0) (decodeSourceList g)

theorem sourceContextShift_zero : sourceContextShift 0 = 0 := by
 simp [sourceContextShift, decodeSourceList_zero, encodeList]

theorem sourceContextShift_cons (a g : Nat) :
 sourceContextShift (sourceCons a g) = sourceCons (sourceShift 0 a) (sourceContextShift g) := by
 simp only [sourceContextShift, sourceCons, decodeSourceList_cons, encodeList]

theorem encodeList_map {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
 encodeList f (xs.map g) = encodeList (f ∘ g) xs := by
 induction xs <;> simp_all [encodeList]

theorem sourceContextShift_encode (Γ : Context) :
 sourceContextShift (encodeContext Γ) = encodeContext (shiftContext Γ) := by
 simp only [sourceContextShift, encodeContext, decodeSourceList_encode, shiftContext, encodeList_map]
 have he : sourceShift 0 ∘ encodeFormula = encodeFormula ∘ shift := by
   funext a; exact sourceShift_encode a
 rw [he]

def sourceBase (r : Nat) : Prop := sourceRowWf r ∧
 ((∃ g a, r = sourceSequent g a ∧ sourceMember a g) ∨
  ∃ g a b, r = sourceSequent g (sourceNode 5 (sourceNode 5 (sourceNode 5 a b) a) a))

def sourceUnary (p r : Nat) : Prop := sourceRowWf r ∧ (
 (∃ g a b, r = sourceSequent g (sourceNode 5 a b) ∧ p = sourceSequent (sourceCons a g) b) ∨
 (∃ g a, r = sourceSequent g a ∧ p = sourceSequent g 0) ∨
 (∃ g a b, r = sourceSequent g a ∧ p = sourceSequent g (sourceNode 3 a b)) ∨
 (∃ g a b, r = sourceSequent g b ∧ p = sourceSequent g (sourceNode 3 a b)) ∨
 (∃ g a b, r = sourceSequent g (sourceNode 4 a b) ∧ p = sourceSequent g a) ∨
 (∃ g a b, r = sourceSequent g (sourceNode 4 a b) ∧ p = sourceSequent g b) ∨
 (∃ g h a, r = sourceSequent h a ∧ p = sourceSequent g a ∧ sourceContextSub g h) ∨
 (∃ g a, r = sourceSequent g (sourceNode 6 a 0) ∧ p = sourceSequent (sourceContextShift g) a) ∨
 (∃ g a t, r = sourceSequent g (sourceSubst 0 t a) ∧ p = sourceSequent g (sourceNode 6 a 0)) ∨
 (∃ g a t, r = sourceSequent g (sourceNode 7 a 0) ∧ p = sourceSequent g (sourceSubst 0 t a)))

def sourceBinary (p q r : Nat) : Prop := sourceRowWf r ∧ (
 (∃ g a b, r = sourceSequent g b ∧ p = sourceSequent g (sourceNode 5 a b) ∧ q = sourceSequent g a) ∨
 (∃ g a b, r = sourceSequent g (sourceNode 3 a b) ∧ p = sourceSequent g a ∧ q = sourceSequent g b) ∨
 (∃ g a b c, r = sourceBranches g a b c ∧ p = sourceSequent (sourceCons a g) c ∧ q = sourceSequent (sourceCons b g) c) ∨
 (∃ g a b c, r = sourceSequent g c ∧ p = sourceSequent g (sourceNode 4 a b) ∧ q = sourceBranches g a b c) ∨
 (∃ g a c, r = sourceSequent g c ∧ p = sourceSequent g (sourceNode 7 a 0) ∧ q = sourceSequent (sourceCons a (sourceContextShift g)) (sourceShift 0 c)))

theorem Base.encode {r : Row} (h : Base r) : sourceBase (encodeRow r) := by
 refine ⟨sourceRowWf_encode r, ?_⟩
 cases h with
 | @ctx Γ a ha =>
   left; exact ⟨encodeContext Γ, encodeFormula a, rfl,
     (sourceMember_encode_iff encodeFormula_injective a Γ).mpr ha⟩
 | pc Γ a b => right; exact ⟨encodeContext Γ, encodeFormula a, encodeFormula b, rfl⟩

theorem Unary.encode {p r : Row} (h : Unary p r) : sourceUnary (encodeRow p) (encodeRow r) := by
 refine ⟨sourceRowWf_encode r, ?_⟩
 cases h with
 | @ii Γ a b =>
   left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @exp Γ a =>
   right; left
   refine ⟨encodeContext Γ, encodeFormula a, ?_⟩
   try rw [sourceContextShift_encode]
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @ce1 Γ a b =>
   right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @ce2 Γ a b =>
   right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @di1 Γ a b =>
   right; right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @di2 Γ a b =>
   right; right; right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @wk Γ Δ a hs =>
   right; right; right; right; right; right; left
   refine ⟨encodeContext Γ, encodeContext Δ, encodeFormula a, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   exact ⟨True.intro,True.intro,(sourceContextSub_encode_iff Γ Δ).mpr hs⟩
 | @allI Γ a =>
   right; right; right; right; right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, ?_⟩
   try rw [sourceContextShift_encode]
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @allE Γ a t =>
   right; right; right; right; right; right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, t, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @exI Γ a t =>
   right; right; right; right; right; right; right; right; right; 
   refine ⟨encodeContext Γ, encodeFormula a, t, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial

theorem Binary.encode {p q r : Row} (h : Binary p q r) : sourceBinary (encodeRow p) (encodeRow q) (encodeRow r) := by
 refine ⟨sourceRowWf_encode r, ?_⟩
 cases h with
 | @ie Γ a b =>
   left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @ci Γ a b =>
   right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @branchPair Γ a b c =>
   right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, encodeFormula c, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @de Γ a b c =>
   right; right; right; left
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula b, encodeFormula c, ?_⟩
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial
 | @exE Γ a c =>
   right; right; right; right; 
   refine ⟨encodeContext Γ, encodeFormula a, encodeFormula c, ?_⟩
   try rw [sourceContextShift_encode]
   simp only [encodeRow, encodeFormula, sourceSequent, sourceBranches, sourceCons,
     sourceContextShift_encode, sourceShift_encode, sourceSubst_encode, encodeContext, encodeList]
   trivial

end ZFR
end

section
/-! unit: NumericTrace (from ProofSources/NumericTrace.lean) -/
section
namespace ZFR
open C209Soundness

/-- Numerical trace validity: the exact zero/cons recursion of
proof_sequence.mm0 traceValid, independently on all natural codes. -/
def numericTraceValid (R : Nat → Nat → Prop) (n : Nat) : Prop :=
  if h : n = 0 then True else
  let p := unpair (n-1)
  numericTraceValid R p.2 ∧ R p.1 p.2
termination_by n
decreasing_by
  have := unpair_right_le (n-1)
  omega

theorem numericTraceValid_zero (R : Nat → Nat → Prop) : numericTraceValid R 0 := by
  rw [numericTraceValid]; trivial

theorem numericTraceValid_cons (R : Nat → Nat → Prop) (r xs : Nat) :
    numericTraceValid R (cantor r xs + 1) ↔ numericTraceValid R xs ∧ R r xs := by
  rw [numericTraceValid]
  simp [sourceUnpair_pair]

attribute [local instance] Classical.propDecidable

def numericTraceDerives (R : Nat → Nat → Prop) (p r : Nat) :=
  numericTraceValid R p ∧ sourceMember r p

theorem Trace.encode_valid {R : Nat → Nat → Prop}
    (hr : ∀ r xs, Rule r xs → R (encodeRow r) (encodeTrace xs))
    {xs : List Row} (hx : Trace xs) : numericTraceValid R (encodeTrace xs) := by
  induction hx with
  | nil => exact numericTraceValid_zero R
  | @cons r xs h ht ih =>
    exact (numericTraceValid_cons R _ _).mpr ⟨ih, hr r xs h⟩

theorem ND.encode_derives {R : Nat → Nat → Prop}
    (hr : ∀ r xs, Rule r xs → R (encodeRow r) (encodeTrace xs))
    {r : Row} (h : ND r) : ∃ p, numericTraceDerives R p (encodeRow r) := by
  obtain ⟨xs, hx, hm⟩ := h.hasTrace
  exact ⟨encodeTrace xs, hx.encode_valid hr,
    (sourceMember_encode_iff encodeRow_injective r xs).mpr hm⟩

end ZFR
end

section
/-! unit: ExactSourceDerives (from ProofSources/ExactSourceDerives.lean) -/
section
namespace ZFR

/-- Exact union of source propositional and quantifier rule relations,
with their existential previous-row witnesses and result well-formedness.
The numeric case predicates are independent definitions on Nat. -/
def sourceFullRules (r xs : Nat) : Prop :=
  sourceBase r ∨ (∃ p, sourceMember p xs ∧ sourceUnary p r) ∨
    ∃ p q, sourceMember p xs ∧ sourceMember q xs ∧ sourceBinary p q r

def sourceFullDerives (p r : Nat) := numericTraceDerives sourceFullRules p r

theorem Rule.encode {r : Row} {xs : List Row} (hr : Rule r xs) :
    sourceFullRules (encodeRow r) (encodeTrace xs) := by
  rcases hr with hb | ⟨p,hp,hu⟩ | ⟨p,q,hp,hq,hb⟩
  · exact Or.inl hb.encode
  · exact Or.inr (Or.inl ⟨encodeRow p,
      (sourceMember_encode_iff encodeRow_injective p xs).mpr hp, hu.encode⟩)
  · exact Or.inr (Or.inr ⟨encodeRow p,encodeRow q,
      (sourceMember_encode_iff encodeRow_injective p xs).mpr hp,
      (sourceMember_encode_iff encodeRow_injective q xs).mpr hq,hb.encode⟩)

/-- Typed derivations compile to independently checked exact numeric source
traces. This does not supply missing ZFR axiom derivations. -/
theorem ND.exact_numeric_derives {r : Row} (h : ND r) :
    ∃ p, sourceFullDerives p (encodeRow r) :=
  h.encode_derives (fun _ _ h => h.encode)

end ZFR
end

section
/-! unit: NumericTheory (from ProofSources/NumericTheory.lean) -/
section
namespace ZFR

def fixedRefl : Formula := (.all (.eq 0 0))

def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))

def sourceZfrFixed (n : Nat) : Prop :=
  n = encodeFormula fixedRefl ∨
  n = encodeFormula fixedSym ∨
  n = encodeFormula fixedTrans ∨
  n = encodeFormula fixedEqElem ∨
  n = encodeFormula fixedExt ∨
  n = encodeFormula fixedEmpty ∨
  n = encodeFormula fixedPair ∨
  n = encodeFormula fixedUnion ∨
  n = encodeFormula fixedPower ∨
  n = encodeFormula fixedOmega ∨
  n = encodeFormula fixedFoundation

theorem sourceZfrFixed_closed {n : Nat} (h : sourceZfrFixed n) : sourceBound 0 n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [sourceBound_encode] <;> simp [fixedRefl,fixedSym,fixedTrans,fixedEqElem,fixedExt,fixedEmpty,fixedPair,fixedUnion,fixedPower,fixedOmega,fixedFoundation,Bound]

def numericIff (a b : Nat) := sourceNode 3 (sourceNode 5 a b) (sourceNode 5 b a)
def numericSeparation (b : Nat) := sourceNode 6 (sourceNode 7 (sourceNode 6
  (numericIff (sourceNode 1 0 1) (sourceNode 3 (sourceNode 1 0 2) b)) 0) 0) 0
def numericFunctionality (a b : Nat) := sourceNode 6 (sourceNode 6 (sourceNode 6
  (sourceNode 5 a (sourceNode 5 b (sourceNode 2 1 0))) 0) 0) 0
def numericReplacement (a b c : Nat) := sourceNode 5 (numericFunctionality a b)
  (sourceNode 6 (sourceNode 7 (sourceNode 6 (numericIff (sourceNode 1 0 1)
    (sourceNode 7 (sourceNode 3 (sourceNode 1 0 3) c) 0)) 0) 0) 0)
def numericAllPrefix : Nat → Nat → Nat
 | 0, a => a
 | n+1, a => sourceNode 6 (numericAllPrefix n a) 0

def numericSeparationCode (phi n : Nat) :=
 numericAllPrefix n (numericSeparation (sourceRename sepIndex 0 phi))
def numericReplacementCode (phi n : Nat) :=
 numericAllPrefix n (numericReplacement (sourceRename repAIndex 0 phi)
  (sourceRename repBIndex 0 phi) (sourceRename repCIndex 0 phi))
def numericClosedSeparation (z : Nat) := sourceBound 0 z ∧
 ∃ phi n, sourceBound (n+1) phi ∧ z = numericSeparationCode phi n
def numericClosedReplacement (z : Nat) := sourceBound 0 z ∧
 ∃ phi n, sourceBound (n+2) phi ∧ z = numericReplacementCode phi n

/-- Exact ZFR: ten fixed core axioms plus Foundation, Separation, Replacement.
Choice is deliberately absent. -/
def sourceZfrAxiom (z : Nat) := sourceZfrFixed z ∨
 numericClosedSeparation z ∨ numericClosedReplacement z

theorem sourceZfrAxiom_closed {z : Nat} (h : sourceZfrAxiom z) : sourceBound 0 z := by
 rcases h with hf | hs | hr
 · exact sourceZfrFixed_closed hf
 · exact hs.1
 · exact hr.1

theorem numericAllPrefix_encode (n : Nat) (a : Formula) :
 numericAllPrefix n (encodeFormula a) = encodeFormula (allPrefix n a) := by
 induction n <;> simp_all [numericAllPrefix, allPrefix, encodeFormula]

theorem numericSeparationCode_encode (n : Nat) (p : Formula) :
 numericSeparationCode (encodeFormula p) n = encodeFormula (separationSchema n p) := by
 simp only [numericSeparationCode, sourceRename_encode, separationSchema]
 rw [show numericSeparation (encodeFormula (rename sepIndex p)) =
   encodeFormula (separationFormula (rename sepIndex p)) from rfl]
 exact numericAllPrefix_encode n _

theorem numericReplacementCode_encode (n : Nat) (p : Formula) :
 numericReplacementCode (encodeFormula p) n = encodeFormula (replacementSchema n p) := by
 simp only [numericReplacementCode, sourceRename_encode, replacementSchema]
 rw [show numericReplacement (encodeFormula (rename repAIndex p))
   (encodeFormula (rename repBIndex p)) (encodeFormula (rename repCIndex p)) =
   encodeFormula (replacementFormula (rename repAIndex p) (rename repBIndex p) (rename repCIndex p)) from rfl]
 exact numericAllPrefix_encode n _

theorem separationSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n+1)) :
 sourceZfrAxiom (encodeFormula (separationSchema n p)) := by
 apply Or.inr; apply Or.inl
 exact ⟨(sourceBound_encode _ _).mpr (separationSchema_closed n p hp),
  encodeFormula p,n,(sourceBound_encode _ _).mpr hp,(numericSeparationCode_encode n p).symm⟩

theorem replacementSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n+2)) :
 sourceZfrAxiom (encodeFormula (replacementSchema n p)) := by
 apply Or.inr; apply Or.inr
 exact ⟨(sourceBound_encode _ _).mpr (replacementSchema_closed n p hp),
  encodeFormula p,n,(sourceBound_encode _ _).mpr hp,(numericReplacementCode_encode n p).symm⟩

theorem coreContext_in_zfr : ∀ p, p ∈ coreContext → sourceZfrAxiom (encodeFormula p) := by
 intro p hp
 simp only [coreContext,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl | rfl | rfl | rfl <;>
  simp [sourceZfrAxiom,sourceZfrFixed,fixedRefl,fixedEqElem,fixedSym,fixedPair,fixedFoundation,
    zfrRefl,zfrEqElem,zfrSym,zfrPair,zfrFoundation]

def sourceTheoryProvable (A : Nat → Prop) (f : Nat) :=
 ∃ G p, (∀ a, sourceMember a G → A a) ∧ sourceFullDerives p (sourceSequent G f)

theorem ND.theoryProvable {Γ : Context} {a : Formula} {A : Nat → Prop}
 (hΓ : ∀ p, p ∈ Γ → A (encodeFormula p)) (h : ND (.seq Γ a)) :
 sourceTheoryProvable A (encodeFormula a) := by
 obtain ⟨p,hp⟩ := h.exact_numeric_derives
 refine ⟨encodeContext Γ,p,?_,hp⟩
 intro c hc
 simp only [sourceMember,encodeContext,decodeSourceList_encode,List.mem_map] at hc
 obtain ⟨a,ha,rfl⟩ := hc
 exact hΓ a ha

end ZFR
end

section
/-! unit: ExactSchemaIndexGraphs (from ProofSources/ExactSchemaIndexGraphs.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
inductive SchemaMap where | sep | repA | repB | repC
 def schemaMap : SchemaMap → Nat → Nat
 | .sep => sepIndex
 | .repA => repAIndex
 | .repB => repBIndex
 | .repC => repCIndex
def schemaIndexGraph : SchemaMap → 𝚺ᴬ₁.Semisentence 3
 | .sep => .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 0)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 3)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 2)])])))))))
 | .repA => .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 2)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)])])))))))
 | .repB => .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 2)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 0)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)])])))))))
 | .repC => .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 0)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)])])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 2)])])))))))
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable def modelSchemaIndex (kind : SchemaMap) (d i : M) : M :=
 let z : M := match kind with | .sep => 0 | .repA => 2 | .repB => 2 | .repC => 0
 let o : M := match kind with | .sep => 3 | .repA => 1 | .repB => 0 | .repC => 1
 let k : M := match kind with | .sep => 2 | .repA => 1 | .repB => 1 | .repC => 2
 if i<d then i else if i=d then d+z else if i=d+1 then d+o else i+k
lemma schemaIndexGraph_eval (kind : SchemaMap) (z d i : M) :
 (schemaIndexGraph kind).val.Evalb ![z,d,i] ↔ z=modelSchemaIndex kind d i := by
 classical
 cases kind <;> by_cases h:i<d <;> by_cases h0:i=d <;> by_cases h1:i=d+1 <;>
 simp [schemaIndexGraph,modelSchemaIndex,h,h0,h1,numeral_eq_natCast]
lemma schemaIndexGraph_total (kind : SchemaMap) : GraphTotalIn (M:=M) (schemaIndexGraph kind) := by
 intro v
 have hv:v=![v 0,v 1] := by
  funext i; refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) j
 rw [hv]
 simp only [schemaIndexGraph_eval]
 exact ⟨_,rfl,fun _ h=>h⟩
lemma modelSchemaIndex_nat (kind : SchemaMap) (d i : Nat) :
 modelSchemaIndex kind d i=sourceRenameIndex (schemaMap kind) d i := by
 cases kind <;> simp only [modelSchemaIndex,sourceRenameIndex,schemaMap,sepIndex,repAIndex,repBIndex,repCIndex]
 all_goals split_ifs <;> omega
end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactWfBranchGraph (from ProofSources/ExactWfBranchGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

/-- Bounded test of literal source-WF branches against earlier 0/1 values. -/
def wfAllowedGraph : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 2)])) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 3)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 4)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 5)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (znthDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![]))))) (znthDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 6)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.numeral 7)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 0)]) (znthDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![]))))))))))

def wfBranchGraph : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
 (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (wfAllowedGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![]))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (wfAllowedGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def modelWfAllowed (h n t a b : M) : Prop :=
 n=0 ∨ (t=1 ∨ t=2) ∨
 ((t=3 ∨ t=4 ∨ t=5) ∧ znth h a=1 ∧ znth h b=1) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ znth h a=1)

lemma wfAllowedGraph_eval (h n t a b : M) :
 wfAllowedGraph.val.Evalb ![h,n,t,a,b] ↔ modelWfAllowed h n t a b := by
 simp [wfAllowedGraph,modelWfAllowed,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,znth_defined.iff,numeral_eq_natCast,eq_comm]

lemma wfAllowedGraph_defined : 𝚺ᴬ₀.Defined
 (fun v : Fin 5 → M => modelWfAllowed (v 0) (v 1) (v 2) (v 3) (v 4)) wfAllowedGraph := .mk (by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3,v 4] := by
   funext i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 exact wfAllowedGraph_eval _ _ _ _ _)

lemma wfBranchGraph_eval (z h n t a b : M) :
 wfBranchGraph.val.Evalb ![z,h,n,t,a,b] ↔
 (modelWfAllowed h n t a b ∧ z=1) ∨ (¬modelWfAllowed h n t a b ∧ z=0) := by
 simp [wfBranchGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,wfAllowedGraph_defined.iff]

lemma wfBranchGraph_total : GraphTotalIn (M := M) wfBranchGraph := by
 intro v
 have hv : v=![v 0,v 1,v 2,v 3,v 4] := by
   funext i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   refine Fin.cases rfl (fun i => ?_) i
   exact Fin.cases rfl (fun x => Fin.elim0 x) i
 rw [hv]
 simp only [wfBranchGraph_eval]
 by_cases h : modelWfAllowed (v 0) (v 1) (v 2) (v 3) (v 4) <;> simp [h]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactWfStepGraph (from ProofSources/ExactWfStepGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

def wfStepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
 (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (radix8ResidueGraph ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceLeftGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sourceRightGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> (![])))) (wfBranchGraph ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelWfStep (h n : M) : M :=
 let t := graphValue radix8ResidueGraph radix8ResidueGraph_total ![n]
 let a := graphValue sourceLeftGraph sourceLeftGraph_total ![n]
 let b := graphValue sourceRightGraph sourceRightGraph_total ![n]
 graphValue wfBranchGraph wfBranchGraph_total ![h,n,t,a,b]

lemma wfStepGraph_eval (z h n : M) : wfStepGraph.val.Evalb ![z,h,n] ↔ z=modelWfStep h n := by
 simp [wfStepGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,
   graphValue_spec radix8ResidueGraph radix8ResidueGraph_total,
   graphValue_spec sourceLeftGraph sourceLeftGraph_total,
   graphValue_spec sourceRightGraph sourceRightGraph_total,
   graphValue_spec wfBranchGraph wfBranchGraph_total,modelWfStep]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]

lemma wfStepGraph_total : GraphTotalIn (M := M) wfStepGraph := by
 intro v
 have hv : v=![v 0,v 1] := by
   funext i; refine Fin.cases rfl (fun j => ?_) i
   exact Fin.cases rfl (fun x => Fin.elim0 x) j
 rw [hv]
 simp only [wfStepGraph_eval]
 exact ⟨_,rfl,fun _ h => h⟩

noncomputable def sourceWfHistory : PR.Construction M (historyBlueprint wfStepGraph) :=
 historyConstruction wfStepGraph wfStepGraph_total

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceWfModel (from ProofSources/ExactSourceWfModel.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelSourceWfCode (n : M) : M :=
 znth ((sourceWfHistory (M := M)).result ![] (n+1)) n

def modelSourceWf (n : M) : Prop := modelSourceWfCode n=1

lemma modelSourceWfCode_step (n : M) : modelSourceWfCode n =
 modelWfStep ((sourceWfHistory (M := M)).result ![] n) n := by
 unfold modelSourceWfCode
 rw [show sourceWfHistory (M := M)=historyConstruction wfStepGraph wfStepGraph_total from rfl]
 rw [history_last]
 apply (wfStepGraph_eval _ _ _).mp
 exact (graphValue_spec wfStepGraph wfStepGraph_total _ _).mpr rfl

lemma modelSourceWfCode_lookup (n w : M) (hi : n<w) :
 znth ((sourceWfHistory (M := M)).result ![] w) n=modelSourceWfCode n :=
 history_stable wfStepGraph wfStepGraph_total ![] n (n+1) w (lt_add_one _) (succ_le_iff_lt.mpr hi)

def sourceWfCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((historyBlueprint wfStepGraph).resultDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]) :> (![])))) (znthDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

def sourceWfFormula : 𝚺ᴬ₁.Semisentence 1 := .mkSigma (sourceWfCodeGraph ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> (![]))))

lemma sourceWfCodeGraph_eval (z n : M) : sourceWfCodeGraph.val.Evalb ![z,n] ↔ z=modelSourceWfCode n := by
 let c := sourceWfHistory (M := M)
 simp [sourceWfCodeGraph,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq,c.result_defined_iff,znth_defined.iff]
 have hv (x : M) : (fun _ : Fin 1 => x)=![x] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 simp [modelSourceWfCode]
 rfl

lemma sourceWfFormula_eval (n : M) : sourceWfFormula.val.Evalb ![n] ↔ modelSourceWf n := by
 simp [sourceWfFormula,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
   Matrix.comp_vecCons',Matrix.empty_eq]
 have hv : (fun _ : Fin 1 => n)=![n] := by
   funext j; have hj : j=0 := Subsingleton.elim _ _; subst j; rfl
 simp only [hv]
 change sourceWfCodeGraph.val.Evalb ![1,n] ↔ _
 rw [sourceWfCodeGraph_eval]
 exact eq_comm

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceWfEquations (from ProofSources/ExactSourceWfEquations.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma modelSourceWfCode_branch (n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) :
 wfBranchGraph.val.Evalb ![modelSourceWfCode n,(sourceWfHistory (M := M)).result ![] n,n,t,a,b] := by
 have he := modelSourceWfCode_step n
 unfold modelWfStep at he
 dsimp only at he
 have ht' := (graphValue_spec radix8ResidueGraph radix8ResidueGraph_total t ![n]).mp ht
 have ha' := (graphValue_spec sourceLeftGraph sourceLeftGraph_total a ![n]).mp ha
 have hb' := (graphValue_spec sourceRightGraph sourceRightGraph_total b ![n]).mp hb
 rw [←ht',←ha',←hb'] at he
 exact (graphValue_spec wfBranchGraph wfBranchGraph_total _ _).mpr he

lemma modelSourceWf_branch (n t a b : M)
 (ht : radix8ResidueGraph.val.Evalb ![t,n])
 (ha : sourceLeftGraph.val.Evalb ![a,n])
 (hb : sourceRightGraph.val.Evalb ![b,n]) :
 modelSourceWf n ↔ modelWfAllowed ((sourceWfHistory (M := M)).result ![] n) n t a b := by
 have h := (wfBranchGraph_eval _ _ _ _ _ _).mp (modelSourceWfCode_branch n t a b ht ha hb)
 by_cases hp : modelWfAllowed ((sourceWfHistory (M := M)).result ![] n) n t a b
 · have hz : modelSourceWfCode n=1 := by simpa [hp] using h
   simp [modelSourceWf,hz,hp]
 · have hz : modelSourceWfCode n=0 := by simpa [hp] using h
   simp [modelSourceWf,hz,hp]

lemma modelSourceWf_zero : modelSourceWf (0:M) := by
 obtain ⟨t,ht,_⟩ := radix8ResidueGraph_total (M := M) ![0]
 obtain ⟨a,ha,_⟩ := sourceLeftGraph_total (M := M) ![0]
 obtain ⟨b,hb,_⟩ := sourceRightGraph_total (M := M) ![0]
 apply (modelSourceWf_branch 0 t a b ht ha hb).mpr
 exact Or.inl rfl

lemma modelSourceWf_node (t a b : M) (ht : t<8) (hn : 0<modelSourceNode t a b) :
 modelSourceWf (modelSourceNode t a b) ↔
 (t=1 ∨ t=2) ∨ ((t=3 ∨ t=4 ∨ t=5) ∧ modelSourceWf a ∧ modelSourceWf b) ∨
 ((t=6 ∨ t=7) ∧ b=0 ∧ modelSourceWf a) := by
 obtain ⟨ht,ha,hb⟩ := source_decoder_node t a b ht
 rw [modelSourceWf_branch _ _ _ _ ht ha hb]
 unfold modelWfAllowed
 rw [modelSourceWfCode_lookup a _ (modelSourceNode_left_lt t a b hn),
   modelSourceWfCode_lookup b _ (modelSourceNode_right_lt t a b hn)]
 simp only [ne_of_gt hn,false_or,modelSourceWf]

end ZFR.ArithmeticRepresentation
end

section
/-! unit: ExactSourceWfNat (from ProofSources/ExactSourceWfNat.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

lemma modelSourceWf_nat (n : Nat) : modelSourceWf n ↔ sourceWf n := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=0
   · subst n
     exact iff_of_true modelSourceWf_zero sourceWf_zero
   let t := n%8
   let a := (C209Soundness.unpair (n/8)).1
   let b := (C209Soundness.unpair (n/8)).2
   have ha : a<n := lt_of_le_of_lt (C209Soundness.unpair_left_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
   have hb : b<n := lt_of_le_of_lt (C209Soundness.unpair_right_le (n/8)) (Nat.div_lt_self (by omega) (by omega))
   have he : n=modelSourceNode t a b := by
     rw [modelSourceNode_nat]
     unfold sourceNode
     dsimp [t,a,b]
     rw [C209Soundness.unpair_spec]
     omega
   have ht : t<8 := by dsimp [t]; omega
   have hp : 0<modelSourceNode t a b := by rw [←he]; omega
   have hnode := modelSourceWf_node t a b ht hp
   rw [←he,ih a ha,ih b hb] at hnode
   rw [sourceWf,dif_neg hn]
   exact hnode

lemma sourceWfFormula_nat (n : Nat) : sourceWfFormula.val.Evalb ![n] ↔ sourceWf n := by
 rw [sourceWfFormula_eval,modelSourceWf_nat]

end ZFR.ArithmeticRepresentation
end


