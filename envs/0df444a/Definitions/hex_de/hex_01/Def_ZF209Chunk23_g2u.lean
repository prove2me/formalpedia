-- Prove2me | Definitions.hex_de.hex_01.Def_ZF209Chunk23_g2u
-- name    : ZF209Chunk23_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:29:44.321396+00:00
-- url     : https://prove2.me/theorems/de014228-90c2-5994-a08e-871d84540025
-- title:
--   ZF209Chunk23_g2u
-- statement:
--   ZF209Chunk23_g2u is a chunk in the ZF209 development, following the published Def_ZF209Chunk22_g2u chunk. It continues the predecessor argument in the staged cont-26 sequence.

module

public import Definitions.hex_d8.hex_77.Def_ZF209Chunk22_g2u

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
/-! unit: NamedInstantiation (from ProofSources/NamedInstantiation.lean) -/
section
namespace ZFR
open C209Soundness

def replaceName (i t : Nat) (ρ : Nat → Nat) (j : Nat) := if j = i then t else ρ j

theorem subst_translate_bind (i t : Nat) (ρ : Nat → Nat) (p : C209Soundness.Formula) :
    subst t (translate (bindName i ρ) p) = translate (replaceName i t ρ) p := by
  unfold subst
  rw [rename_translate]
  congr 1
  funext j
  by_cases h : j = i <;> simp [bindName,replaceName,h,substMap]

theorem subst_translateCode_bind (i t : Nat) (ρ : Nat → Nat) (n : Nat) :
    subst t (translateCode (bindName i ρ) n) = translateCode (replaceName i t ρ) n :=
  subst_translate_bind i t ρ (decodeNat n)
end ZFR
end

section
/-! unit: HeadTwoTemplate (from ProofSources/HeadTwoTemplate.lean) -/
section
namespace ZFR
open C209Soundness

theorem translateCode_one (ρ : Nat → Nat) : translateCode ρ 1 = .mem (ρ 0) (ρ 0) :=
  translateCode_mem ρ 0 0

theorem ND.weaken_cons {Γ : Context} {p q : Formula} (h : ND (.seq Γ p)) :
    ND (.seq (q::Γ) p) := ND.wk (fun _ ha => List.mem_cons_of_mem _ ha) h

/-- Logical part of exact head2. The irreflexivity premise must be supplied
by a concrete source Foundation derivation, not model soundness. -/
theorem nd_head2_from_irreflexivity {Γ : Context} (hr : zfrRefl ∈ Γ)
    (irr : ∀ i, ND (.seq Γ (.imp (.mem i i) .bot))) (d h : Nat) :
    ND (.seq Γ (translateCode id
      (4*cantor (4*cantor (4*cantor (4*cantor h d+3) 1) d+2) 1))) := by
  apply nd_imp_code_intro
  apply ND.exp
  have hp : 4*cantor (4*cantor h d+3) 1 ≠ 0 := by
    have := cantor_ge_right (4*cantor h d+3) 1; omega
  have ha : ND (.seq (translateCode id (4*cantor (4*cantor (4*cantor h d+3) 1) d+2)::Γ)
      (.all (translateCode (bindName d id) (4*cantor (4*cantor h d+3) 1)))) := by
    rw [← translateCode_all]; exact ND.ctx (by simp)
  have hi := ND.allE h ha
  rw [subst_translateCode_bind, translateCode_imp_pos _ _ _ hp,
    translateCode_eq, translateCode_one] at hi
  have heq : replaceName d h id h = h := by simp [replaceName]
  have hd : replaceName d h id d = h := by simp [replaceName]
  rw [heq, hd] at hi
  exact ND.ie (irr (replaceName d h id 0)).weaken_cons
    (ND.ie hi (nd_refl_instance hr h).weaken_cons)

end ZFR
end

section
/-! unit: HeadSixTemplate (from ProofSources/HeadSixTemplate.lean) -/
section
namespace ZFR
open C209Soundness

theorem instantiate_shadowed (d : Nat) (p : C209Soundness.Formula) :
    subst (d+1) (translate (bindName d (bindName d id)) p) =
      shift (translate id p) := by
  rw [subst_translate_bind]
  unfold shift
  rw [rename_translate]
  congr 1
  funext j
  by_cases he : j = d
  · subst j; simp [replaceName, bindName]
  · simp [replaceName, bindName,he]

theorem nd_head6_from_irreflexivity {Γ : Context}
    (irr : ∀ i, ND (.seq Γ (.imp (.mem i i) .bot))) (d h : Nat) :
    ND (.seq Γ (translateCode id
      (4*cantor (4*cantor (4*cantor (4*cantor (4*cantor h d+2) 1) d+2) 1) h))) := by
  let H := translateCode id h
  let B := translateCode id (4*cantor (4*cantor (4*cantor h d+2) 1) d+2)
  have hc : 4*cantor (4*cantor h d+2) 1 ≠ 0 := by
    have := cantor_ge_right (4*cantor h d+2) 1; omega
  have hb : 4*cantor (4*cantor (4*cantor (4*cantor h d+2) 1) d+2) 1 ≠ 0 := by
    have := cantor_ge_right (4*cantor (4*cantor (4*cantor h d+2) 1) d+2) 1; omega
  apply nd_imp_code_intro
  rw [translateCode_imp_pos _ _ _ hb, translateCode_one]
  change ND (.seq (.imp B (.mem 0 0)::Γ) H)
  apply ND.ie (ND.pc _ H .bot)
  apply ND.ii
  apply ND.exp
  have hp : ND (.seq (.imp H .bot :: .imp B (.mem 0 0)::Γ) B) := by
    dsimp [B]
    rw [translateCode_all, translateCode_imp_pos _ _ _ hc, translateCode_all]
    apply ND.allI
    apply ND.ii
    have ha : ND (.seq
        ((translateCode (bindName d (bindName d id)) h).all ::
          shiftContext (.imp H .bot :: .imp B (.mem 0 0)::Γ))
        (.all (translateCode (bindName d (bindName d id)) h))) := ND.ctx (by simp)
    have hi := ND.allE (d+1) ha
    change ND (.seq _ (subst (d+1) (translate (bindName d (bindName d id)) (decodeNat h)))) at hi
    rw [instantiate_shadowed] at hi
    apply ND.exp
    apply ND.ie (a := shift H)
    · apply ND.ctx
      simp [shiftContext,shift,rename]
    · simpa only [B, translateCode_all, translateCode_imp_pos _ _ _ hc] using (show ND (.seq _ (shift H)) from hi)
  have hf : ND (.seq (.imp H .bot :: .imp B (.mem 0 0)::Γ) (.mem 0 0)) :=
    ND.ie (ND.ctx (by simp)) hp
  exact ND.ie (irr 0).weaken_cons.weaken_cons hf

end ZFR
end

section
/-! unit: QuantifierCommutation (from ProofSources/QuantifierCommutation.lean) -/
section
namespace ZFR

def swap01 : Nat → Nat
 | 0 => 1
 | 1 => 0
 | n+2 => n+2

theorem commute_substitutions (p : Formula) :
    subst 1 (rename (lift (substMap 0))
      (rename (lift (lift Nat.succ)) (rename (lift (lift Nat.succ)) p))) =
    rename swap01 p := by
  simp only [subst, rename_comp]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Universal quantifiers commute after the required de Bruijn exchange. -/
theorem nd_all_commute (Γ : Context) (p : Formula) :
    ND (.seq Γ (.imp (.all (.all p)) (.all (.all (rename swap01 p))))) := by
  apply ND.ii
  apply ND.allI
  apply ND.allI
  have hc : ND (.seq (shiftContext (shiftContext (.all (.all p)::Γ)))
    (.all (.all (rename (lift (lift Nat.succ)) (rename (lift (lift Nat.succ)) p))))) := by
    apply ND.ctx
    simp [shiftContext, shift, rename]
  have hs := ND.allE 1 (ND.allE 0 hc)
  simp only [subst, rename] at hs
  change ND (.seq _ (subst 1 (rename (lift (substMap 0))
    (rename (lift (lift Nat.succ)) (rename (lift (lift Nat.succ)) p))))) at hs
  rw [commute_substitutions] at hs
  exact hs

end ZFR
end

section
/-! unit: HeadFiveTemplate (from ProofSources/HeadFiveTemplate.lean) -/
section
namespace ZFR
open C209Soundness

theorem swap_named_binders (a d : Nat) (had : a ≠ d) (p : C209Soundness.Formula) :
    rename swap01 (translate (bindName a (bindName d id)) p) =
    translate (bindName d (bindName a id)) p := by
  rw [rename_translate]
  congr 1
  funext j
  by_cases ha : j = a
  · subst j; simp [bindName, had, swap01]
  · by_cases hd : j = d
    · subst j; simp [bindName, ha, swap01]
    · simp [bindName, ha, hd, swap01]

theorem nd_head5_code (Γ : Context) (a d h : Nat) :
    ND (.seq Γ (translateCode id
      (4*cantor (4*cantor (4*cantor h a+2) d+2)
        (4*cantor (4*cantor h d+2) a+2)))) := by
  by_cases had : a = d
  · subst a
    apply nd_imp_code_intro
    exact ND.ctx (by simp)
  · have hp : 4*cantor (4*cantor (4*cantor h a+2) d+2)
        (4*cantor (4*cantor h d+2) a+2) ≠ 0 := by
      have := cantor_ge_right (4*cantor (4*cantor h a+2) d+2)
        (4*cantor (4*cantor h d+2) a+2)
      omega
    rw [translateCode_imp_pos _ _ _ hp]
    simp only [translateCode_all]
    have ht := nd_all_commute Γ (translate (bindName a (bindName d id)) (decodeNat h))
    rw [swap_named_binders a d had] at ht
    exact ht

end ZFR
end

section
/-! unit: HeadEqualityTemplates (from ProofSources/HeadEqualityTemplates.lean) -/
section
namespace ZFR
open C209Soundness

theorem nd_head3_code {Γ : Context} (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ)
    (a d h : Nat) : ND (.seq Γ (translateCode id
      (4*cantor (4*cantor h d+3) (4*cantor (4*cantor a h+1) (4*cantor a d+1))))) := by
  have hp : 4*cantor (4*cantor a h+1) (4*cantor a d+1) ≠ 0 := by
    have := cantor_ge_right (4*cantor a h+1) (4*cantor a d+1); omega
  have hq : 4*cantor (4*cantor h d+3) (4*cantor (4*cantor a h+1) (4*cantor a d+1)) ≠ 0 := by
    have := cantor_ge_left (4*cantor h d+3) (4*cantor (4*cantor a h+1) (4*cantor a d+1)); omega
  rw [translateCode_imp_pos _ _ _ hq, translateCode_imp_pos _ _ _ hp]
  simp only [translateCode_eq, translateCode_mem, id_eq]
  exact nd_mem_container_eq hr he a h d

theorem nd_head4_code {Γ : Context} (hr : zfrRefl ∈ Γ) (he : zfrEqElem ∈ Γ)
    (a d h : Nat) : ND (.seq Γ (translateCode id
      (4*cantor (4*cantor h d+1) (4*cantor (4*cantor h a+3) (4*cantor a d+1))))) := by
  have hp : 4*cantor (4*cantor h a+3) (4*cantor a d+1) ≠ 0 := by
    have := cantor_ge_right (4*cantor h a+3) (4*cantor a d+1); omega
  have hq : 4*cantor (4*cantor h d+1) (4*cantor (4*cantor h a+3) (4*cantor a d+1)) ≠ 0 := by
    have := cantor_ge_left (4*cantor h d+1) (4*cantor (4*cantor h a+3) (4*cantor a d+1)); omega
  rw [translateCode_imp_pos _ _ _ hq, translateCode_imp_pos _ _ _ hp]
  simp only [translateCode_eq, translateCode_mem, id_eq]
  exact nd_mem_element_eq hr he h d a

end ZFR
end

section
/-! unit: CodeSemantics (from ProofSources/CodeSemantics.lean) -/
section
namespace C209Soundness
universe u
variable {α : Type u}

theorem Formula.code_zero_true (p : Formula) (hz : p.code = 0)
    (mem : α → α → Prop) (s : Assignment α) : p.eval mem s := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq =>
      have hq := cantor_ge_right p.code q.code
      have hq0 : q.code = 0 := by simp only [Formula.code] at hz; omega
      intro _
      exact ihq hq0
  | mem i j => simp only [Formula.code] at hz; omega
  | all i p ih => simp only [Formula.code] at hz; omega
  | eq i j => simp only [Formula.code] at hz; omega

theorem Formula.code_eval_unique (n : Nat) :
    ∀ p q : Formula, p.code = n → q.code = n →
      ∀ (mem : α → α → Prop) (s : Assignment α), p.eval mem s ↔ q.eval mem s := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro p q hp hq mem s
      by_cases hz : n = 0
      · exact ⟨fun _ => q.code_zero_true (hq.trans hz) mem s, fun _ => p.code_zero_true (hp.trans hz) mem s⟩
      · cases p <;> cases q <;> simp only [Formula.code] at hp hq
        all_goals try omega
        case imp.imp a b c d =>
          have habc : cantor a.code b.code = cantor c.code d.code := by omega
          obtain ⟨hac, hbd⟩ := cantor_injective habc
          have ha : a.code < n := by have h := cantor_ge_left a.code b.code; omega
          have hb : b.code < n := by have h := cantor_ge_right a.code b.code; omega
          simp only [Formula.eval]
          rw [ih a.code ha a c rfl hac.symm mem s, ih b.code hb b d rfl hbd.symm mem s]
        case mem.mem a b c d =>
          have habc : cantor a b = cantor c d := by omega
          obtain ⟨ha, hb⟩ := cantor_injective habc
          subst c; subst d
          exact Iff.rfl
        case all.all i a j b =>
          have habc : cantor a.code i = cantor b.code j := by omega
          obtain ⟨hab, hij⟩ := cantor_injective habc
          subst j
          have ha : a.code < n := by have h := cantor_ge_left a.code i; omega
          constructor
          · intro h v
            exact (ih a.code ha a b rfl hab.symm mem (update s i v)).mp (h v)
          · intro h v
            exact (ih a.code ha a b rfl hab.symm mem (update s i v)).mpr (h v)
        case eq.eq a b c d =>
          have habc : cantor a b = cantor c d := by omega
          obtain ⟨ha, hb⟩ := cantor_injective habc
          subst c; subst d
          exact Iff.rfl

def decode (n : Nat) : Formula := decodeNat n
theorem decode_code (n : Nat) : (decode n).code = n := decodeNat_code n
def evalCode (mem : α → α → Prop) (n : Nat) (s : Assignment α) : Prop :=
  (decode n).eval mem s

theorem evalCode_of_formula (p : Formula) (mem : α → α → Prop) (s : Assignment α) :
    evalCode mem p.code s ↔ p.eval mem s :=
  Formula.code_eval_unique p.code (decode p.code) p (decode_code p.code) rfl mem s

theorem evalCode_self_independent (n : Nat) (mem : α → α → Prop)
    (s : Assignment α) (v : α) : evalCode mem n (update s n v) ↔ evalCode mem n s := by
  unfold evalCode
  have h := (decode n).eval_self_independent mem s v
  rw [decode_code] at h
  exact h

end C209Soundness
end

section
/-! unit: NumericSemantics (from ProofSources/NumericSemantics.lean) -/
section
namespace C209Soundness
universe u
variable {α : Type u}
def impCode (a b : Nat) : Nat := 4*cantor a b
def memCode (a b : Nat) : Nat := 4*cantor a b+1
def allCode (x a : Nat) : Nat := 4*cantor a x+2
def eqCode (a b : Nat) : Nat := 4*cantor a b+3

theorem evalCode_imp (mem : α → α → Prop) (a b : Nat) (s : Assignment α) :
    evalCode mem (impCode a b) s ↔ (evalCode mem a s → evalCode mem b s) := by
  have h := evalCode_of_formula (.imp (decode a) (decode b)) mem s
  simpa only [Formula.code, Formula.eval, decode_code, impCode, evalCode] using h

theorem evalCode_mem (mem : α → α → Prop) (a b : Nat) (s : Assignment α) :
    evalCode mem (memCode a b) s ↔ mem (s a) (s b) := by
  exact evalCode_of_formula (.mem a b) mem s

theorem evalCode_all (mem : α → α → Prop) (x a : Nat) (s : Assignment α) :
    evalCode mem (allCode x a) s ↔ ∀ v, evalCode mem a (update s x v) := by
  have h := evalCode_of_formula (.all x (decode a)) mem s
  simpa only [Formula.code, Formula.eval, decode_code, allCode, evalCode] using h

theorem evalCode_eq (mem : α → α → Prop) (a b : Nat) (s : Assignment α) :
    evalCode mem (eqCode a b) s ↔ s a = s b :=
  evalCode_of_formula (.eq a b) mem s

theorem evalCode_one_false (mem : α → α → Prop) (irreflexive : ∀ x, ¬ mem x x)
    (s : Assignment α) : evalCode mem 1 s ↔ False := by
  have h : memCode 0 0 = 1 := rfl
  rw [← h, evalCode_mem]
  exact ⟨fun hm => irreflexive (s 0) hm, False.elim⟩

def head1Code (a d h : Nat) := impCode (allCode d a) (impCode (allCode d (impCode a h)) (allCode d h))
def head2Code (_a d h : Nat) := impCode (allCode d (impCode (eqCode h d) 1)) 1
def head3Code (a d h : Nat) := impCode (eqCode h d) (impCode (memCode a h) (memCode a d))
def head4Code (a d h : Nat) := impCode (memCode h d) (impCode (eqCode h a) (memCode a d))
def head5Code (a d h : Nat) := impCode (allCode d (allCode a h)) (allCode a (allCode d h))
def head6Code (_a d h : Nat) := impCode (impCode (allCode d (impCode (allCode d h) 1)) 1) h
def rho8Code (a d h v : Nat) := impCode (impCode (impCode h v) d) (impCode (impCode d h) (impCode a h))

theorem eval_head1 (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head1Code a d h) s := by
  simp only [head1Code, evalCode_imp, evalCode_all]
  exact head1_sound d (evalCode mem a) (evalCode mem h) s

theorem eval_head2 (mem : α → α → Prop) (irr : ∀ x, ¬ mem x x) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head2Code a d h) s := by
  simp only [head2Code, evalCode_imp, evalCode_all, evalCode_eq, evalCode_one_false mem irr]
  exact head2_sound d h s

theorem eval_head3 (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head3Code a d h) s := by
  simp only [head3Code, evalCode_imp, evalCode_mem, evalCode_eq]
  exact head3_sound mem a d h s

theorem eval_head4 (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head4Code a d h) s := by
  simp only [head4Code, evalCode_imp, evalCode_mem, evalCode_eq]
  exact head4_sound mem a d h s

theorem eval_head5 (mem : α → α → Prop) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head5Code a d h) s := by
  simp only [head5Code, evalCode_imp, evalCode_all]
  exact head5_sound a d (evalCode mem h) s

theorem eval_head6 (mem : α → α → Prop) (irr : ∀ x, ¬ mem x x) (a d h : Nat) (s : Assignment α) :
    evalCode mem (head6Code a d h) s := by
  simp only [head6Code, evalCode_imp, evalCode_all, evalCode_one_false mem irr]
  exact head6_sound d (evalCode mem h) s

theorem eval_rho8 (mem : α → α → Prop) (a d h v : Nat) (s : Assignment α) :
    evalCode mem (rho8Code a d h v) s := by
  simp only [rho8Code, evalCode_imp]
  exact rho8_sound _ _ _ _

end C209Soundness
end

section
/-! unit: CoreAxiomTemplates (from ProofSources/CoreAxiomTemplates.lean) -/
section
namespace ZFR
open C209Soundness

/-- A literal finite subset of the ZFR fixed axiom list. -/
def coreContext : Context := [zfrRefl,zfrEqElem,zfrSym,zfrPair,zfrFoundation]

theorem coreContext_closed : ClosedContext coreContext := by
  intro p hp
  simp only [coreContext, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [zfrRefl,zfrEqElem,zfrSym,zfrPair,zfrFoundation,Bound]

theorem core_irreflexivity (i : Nat) : ND (.seq coreContext (.imp (.mem i i) .bot)) :=
  nd_irreflexivity (by simp [coreContext]) (by simp [coreContext])
    (by simp [coreContext]) (by simp [coreContext]) (by simp [coreContext]) i

theorem core_head1 (a d h : Nat) : ND (.seq coreContext (translateCode id (head1Code a d h))) :=
  nd_head1_code coreContext a d h

theorem core_head2 (a d h : Nat) : ND (.seq coreContext (translateCode id (head2Code a d h))) :=
  nd_head2_from_irreflexivity (by simp [coreContext]) core_irreflexivity d h

theorem core_head3 (a d h : Nat) : ND (.seq coreContext (translateCode id (head3Code a d h))) :=
  nd_head3_code (by simp [coreContext]) (by simp [coreContext]) a d h

theorem core_head4 (a d h : Nat) : ND (.seq coreContext (translateCode id (head4Code a d h))) :=
  nd_head4_code (by simp [coreContext]) (by simp [coreContext]) a d h

theorem core_head5 (a d h : Nat) : ND (.seq coreContext (translateCode id (head5Code a d h))) :=
  nd_head5_code coreContext a d h

theorem core_head6 (a d h : Nat) : ND (.seq coreContext (translateCode id (head6Code a d h))) :=
  nd_head6_from_irreflexivity core_irreflexivity d h

theorem core_rho8 (a d h v : Nat) : ND (.seq coreContext (translateCode id (rho8Code a d h v))) :=
  nd_rho8_code coreContext a d h v

end ZFR
end

section
/-! unit: RankHullSourceSchemas (from ProofSources/RankHullSourceSchemas.lean) -/
section
namespace ZFR

def sourceIff (a b : Formula) := Formula.and (.imp a b) (.imp b a)
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
def allPrefix : Nat → Formula → Formula
 | 0, a => a
 | n+1, a => .all (allPrefix n a)

def sepIndex (i : Nat) := if i=0 then 0 else i+2
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))

theorem Bound.rename {a : Formula} {n m : Nat} (ha : Bound a n) (σ : Nat → Nat)
 (hσ : ∀ i, i<n → σ i<m) : Bound (ZFR.rename σ a) m := by
 induction a generalizing n m σ with
 | bot => trivial
 | mem i j => exact ⟨hσ i ha.1,hσ j ha.2⟩
 | eq i j => exact ⟨hσ i ha.1,hσ j ha.2⟩
 | and a b ia ib => exact ⟨ia ha.1 σ hσ,ib ha.2 σ hσ⟩
 | or a b ia ib => exact ⟨ia ha.1 σ hσ,ib ha.2 σ hσ⟩
 | imp a b ia ib => exact ⟨ia ha.1 σ hσ,ib ha.2 σ hσ⟩
 | all a ia =>
   apply ia ha (lift σ)
   intro i hi; cases i with
   | zero => simp [lift]
   | succ i => have hh := hσ i (by omega); simp [lift]; omega
 | ex a ia =>
   apply ia ha (lift σ)
   intro i hi; cases i with
   | zero => simp [lift]
   | succ i => have hh := hσ i (by omega); simp [lift]; omega

theorem bound_allPrefix (n m : Nat) (a : Formula) : Bound (allPrefix n a) m ↔ Bound a (m+n) := by
 induction n generalizing m with
 | zero => simp [allPrefix]
 | succ n ih => simpa [allPrefix, Bound, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (m+1)

theorem separationSchema_closed (n : Nat) (phi : Formula) (h : Bound phi (n+1)) :
 Bound (separationSchema n phi) 0 := by
 have hr : Bound (rename sepIndex phi) (n+3) := h.rename sepIndex (by
   intro i hi; unfold sepIndex; split <;> omega)
 apply (bound_allPrefix n 0 _).mpr
 simpa [separationFormula, sourceIff, Bound, Nat.add_assoc] using hr

theorem replacementSchema_closed (n : Nat) (phi : Formula) (h : Bound phi (n+2)) :
 Bound (replacementSchema n phi) 0 := by
 have ha : Bound (rename repAIndex phi) (n+3) := h.rename repAIndex (by
   intro i hi; unfold repAIndex; split <;> (try split) <;> omega)
 have hb : Bound (rename repBIndex phi) (n+3) := h.rename repBIndex (by
   intro i hi; unfold repBIndex; split <;> (try split) <;> omega)
 have hc : Bound (rename repCIndex phi) (n+4) := h.rename repCIndex (by
   intro i hi; unfold repCIndex; split <;> (try split) <;> omega)
 apply (bound_allPrefix n 0 _).mpr
 simp [replacementFormula, functionalityFormula, sourceIff, Bound, Nat.add_assoc, ha, hb, hc]

/-- Typed counterparts of the exact guarded schema recognizers, not added ND rules. -/
def ClosedSeparation (a : Formula) := Bound a 0 ∧ ∃ phi n, Bound phi (n+1) ∧ a = separationSchema n phi
theorem separationSchema_recognized (n : Nat) (phi : Formula) (h : Bound phi (n+1)) :
 ClosedSeparation (separationSchema n phi) := ⟨separationSchema_closed n phi h, phi,n,h,rfl⟩
def liftN : Nat → (Nat → Nat) → (Nat → Nat)
 | 0, σ => σ
 | n+1, σ => lift (liftN n σ)

theorem liftN_comm (n : Nat) (σ : Nat → Nat) : liftN n (lift σ) = lift (liftN n σ) := by
 induction n <;> simp_all [liftN]

theorem rename_allPrefix (n : Nat) (a : Formula) (σ : Nat → Nat) :
 rename σ (allPrefix n a) = allPrefix n (rename (liftN n σ) a) := by
 induction n generalizing σ with
 | zero => rfl
 | succ n ih => simp [allPrefix, rename, ih, liftN, liftN_comm]

end ZFR
end


