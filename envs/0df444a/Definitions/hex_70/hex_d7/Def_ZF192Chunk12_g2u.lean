-- Prove2me | Definitions.hex_70.hex_d7.Def_ZF192Chunk12_g2u
-- name    : ZF192Chunk12_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:30:42.38227+00:00
-- url     : https://prove2.me/theorems/70d7941b-6118-5baf-9bdc-05b74f4ff4b2
-- title:
--   ZF192Chunk12_g2u
-- statement:
--   ZF192Chunk12_g2u is chunk 12 of the ZF192 definition chain in the Palomar ZF192 development, importing the published server module Def_ZF192Chunk11_g2u. It carries the 10 Calculus units (Decoding/Evaluation/HeadEvaluation/Gate Assignments,Template,Literal,Code/Standard History,Derivation/Generic RestrictedImplication) preserved verbatim from the keeper body modulo ONLY (a) L3 repoint Definitions.Def_ZF192Chunk11 -> Definitions.Def_ZF192Chunk11_g2u, (b) deletion of keeper L456 local infixr notation line, and (c) parse-driven rewrite of all 607 arrow uses on 145 lines to explicit imp application form per Chunk09/10/11_g2u precedent (keeper metadata server_notes). Formalization Note: Definitions-chunk submission; predecessor Def_ZF192Chunk11_g2u SERVER (PUBLISHED run487 3rd poll, job 2d57567f, tid 414b3b8e, server sha 3a05996f); FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); keeper metadata STAGED-VALIDATED-PRESTAGE publishable with own EXIT0; gate487 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF192Chunk12_g2u (3.2s) WALL 3.95s <=120s pinned v4.33.1 shared-cache zf192 sandbox (sandbox file byte-identical to staged chunk, sha asserted), FULL64 recomputed fresh == keeper metadata.

module

public import Definitions.hex_41.hex_4b.Def_ZF192Chunk11_g2u
public import Std

set_option autoImplicit false
@[expose] public section

section
/-! unit: ZF192Support.Calculus.Codes.Decoding (from ZF192Support/Calculus/Codes/Decoding.lean) -/
section
namespace CCodeSoundness

def decodeNat (n : Nat) : Formula :=
  if h : n=0 then .truth else
    let p := unpair (n/4)
    if n%4=0 then .imp (decodeNat p.1) (decodeNat p.2)
    else if n%4=1 then .mem p.1 p.2
    else if n%4=2 then .all p.2 (decodeNat p.1)
    else .eq p.1 p.2
termination_by n
decreasing_by
  all_goals
    have hq : n/4 < n := Nat.div_lt_self (by omega) (by omega)
    have ha := unpair_left_le (n/4)
    have hb := unpair_right_le (n/4)
    omega

theorem decodeNat_code (n : Nat) : (decodeNat n).code = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [decodeNat]
      split
      · rename_i hz
        simp only [Formula.code]
        omega
      · rename_i hn
        have hq : n/4 < n := Nat.div_lt_self (by omega) (by omega)
        have ha : (unpair (n/4)).1 < n := Nat.lt_of_le_of_lt (unpair_left_le _) hq
        have hb : (unpair (n/4)).2 < n := Nat.lt_of_le_of_lt (unpair_right_le _) hq
        have he := Nat.mod_add_div n 4
        have ht := Nat.mod_lt n (by decide : 0<4)
        dsimp only
        split
        · rename_i h0
          simp only [Formula.code, ih _ ha, ih _ hb, unpair_spec]
          omega
        · rename_i h0
          split
          · rename_i h1
            simp only [Formula.code, unpair_spec]
            omega
          · rename_i h1
            split
            · rename_i h2
              simp only [Formula.code, ih _ ha, unpair_spec]
              omega
            · rename_i h2
              simp only [Formula.code, unpair_spec]
              omega

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Codes.Evaluation (from ZF192Support/Calculus/Codes/Evaluation.lean) -/
section
namespace CCodeSoundness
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

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Codes.HeadEvaluation (from ZF192Support/Calculus/Codes/HeadEvaluation.lean) -/
section
namespace CCodeSoundness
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

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Gate.Assignments (from ZF192Support/Calculus/Gate/Assignments.lean) -/
section
namespace CCodeSoundness
universe u
variable {α : Type u}

theorem update_shadow (s : Assignment α) (i j : Nat) (x y z : α) :
    update (update (update s i x) j y) i z = update (update s j y) i z := by
  funext k
  by_cases h : k = i
  · subst k; simp [update]
  · simp [update, h]

theorem evalCode_erase_self_under_two (n i j : Nat) (hni : n ≠ i) (hnj : n ≠ j)
    (mem : α → α → Prop) (s : Assignment α) (c x y : α) :
    evalCode mem n (update (update (update s n c) i x) j y) ↔
      evalCode mem n (update (update s i x) j y) := by
  rw [update_commute s n i hni c x,
    update_commute (update s i x) n j hnj c y]
  exact evalCode_self_independent n mem (update (update s i x) j y) c

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Gate.Template (from ZF192Support/Calculus/Gate/Template.lean) -/
/- Semantic gate components. No ZF formalism/proof transformation is asserted here.
   The empty/singleton and hull-representability hypotheses remain explicit. -/
section
namespace CCodeSoundness
universe u
variable {α : Type u}

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Gate.Literal (from ZF192Support/Calculus/Gate/Literal.lean) -/
section
namespace CCodeSoundness
universe u
variable {α : Type u}

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Gate.Code (from ZF192Support/Calculus/Gate/Code.lean) -/
section
namespace CCodeSoundness
universe u
variable {α : Type u}
def pointedGateCode (a d h : Nat) : Nat :=
  (impCode (impCode (impCode (eqCode h d) (allCode a (eqCode h d))) (impCode (impCode (memCode h d) (allCode a (memCode h d))) (allCode a (impCode (allCode h (impCode (memCode h a) (impCode (allCode d (impCode a (impCode (allCode d (impCode (allCode a (impCode (memCode a d) (memCode a h))) (allCode h (impCode a (impCode (allCode h (impCode a (impCode (memCode h a) 1))) 1))))) 1))) 1))) (impCode (impCode a (memCode h a)) 1))))) 1)

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Standard.History (from ZF192Support/Calculus/Standard/History.lean) -/
section
namespace CCodeSoundness

def ExactAxiom (n : Nat) : Prop :=
  n = 0 ∨ ∃ a d h u : Nat,
    n = head1Code a d h ∨ n = head2Code a d h ∨
    n = head3Code a d h ∨ n = head4Code a d h ∨
    n = head5Code a d h ∨ n = head6Code a d h ∨
    (u ≤ d ∧ n = rho8Code a d h u) ∨
    (a ≠ d ∧ a ≠ h ∧ n = pointedGateCode a d h)

inductive ExactHistory : List Nat → Prop
  | nil : ExactHistory []
  | axRule (n : Nat) (xs : List Nat) : ExactHistory xs → ExactAxiom n → ExactHistory (n :: xs)
  | mp (b c : Nat) (xs : List Nat) :
      ExactHistory xs → b ∈ xs → impCode b c ∈ xs → ExactHistory (c :: xs)
  | gen (i b : Nat) (xs : List Nat) :
      ExactHistory xs → b ∈ xs → ExactHistory (allCode i b :: xs)

def ExactProvable (n : Nat) : Prop := ∃ xs, ExactHistory xs ∧ n ∈ xs

universe u
variable {α : Type u}

end CCodeSoundness
end

section
/-! unit: ZF192Support.Calculus.Standard.Derivation (from ZF192Support/Calculus/Standard/Derivation.lean) -/
section
/-! # Derivations in the machine's calculus

The machine searches the numeric calculus `CCodeSoundness.ExactHistory`. This file
gives the same calculus as derivation trees, in the notation of PA196's logic
kernel (the two calculi share codes, heads and the restricted propositional
axiom; only the gate body differs), and proves that every tree yields an accepted
history. The kernel files that follow are adapted from PA196. -/
namespace ZF192Support.CKernel
open CCodeSoundness

def pair (a b : Nat) : Nat := cantor a b

def wim (a b : Nat) := 4 * pair a b
def wel (a b : Nat) := 4 * pair a b + 1
def wal (a b : Nat) := 4 * pair b a + 2
def weq (a b : Nat) := 4 * pair a b + 3
def wn (a : Nat) := wim a 1
def wa (a b : Nat) := wn (wim a (wn b))
def wex (a b : Nat) := wn (wal a (wn b))
def iffCode (a b : Nat) := wa (wim a b) (wim b a)

def head1 (d h : Nat) := wim (wex d (wal d h)) h
def head2 (d a h : Nat) := wim (wal d (wal a h)) (wal a (wal d h))
def head3 (h d a : Nat) := wim (wel h d) (wim (weq h a) (wel a d))
def head4 (h d a : Nat) := wim (weq h d) (wim (wel a h) (wel a d))
def head5 (d h : Nat) := wex d (weq h d)
def head6 (d a h : Nat) := wim (wal d a) (wim (wal d (wim a h)) (wal d h))
def rho8 (a b c u : Nat) := wim (wim (wim c u) a) (wim (wim a c) (wim b c))

def eqVac (a b c : Nat) := wim (weq a b) (wal c (weq a b))
def memVac (a b c : Nat) := wim (wel a b) (wal c (wel a b))
/-- The body of the pointed Scott-hull gate, quantified over label `c`. -/
def qGate (a b c : Nat) : Nat := allCode c (gateBody c b a)
  where gateBody (a d h : Nat) : Nat := (impCode (allCode h (impCode (memCode h a) (impCode (allCode d (impCode a (impCode (allCode d (impCode (allCode a (impCode (memCode a d) (memCode a h))) (allCode h (impCode a (impCode (allCode h (impCode a (impCode (memCode h a) 1))) 1))))) 1))) 1))) (impCode (impCode a (memCode h a)) 1))
def oldGate (a b c : Nat) := wn (wim (memVac a b c) (qGate a b c))
/-- The machine's gate: label `c` must differ from `a` and `b`. -/
def bundle (a b c : Nat) := wn (wim (eqVac a b c) (wim (memVac a b c) (qGate a b c)))

theorem bundle_eq (a b c : Nat) : bundle a b c = pointedGateCode c b a := rfl


inductive Derivation : Nat → Type where
  | mp {a b} : Derivation a → Derivation (wim a b) → Derivation b
  | all (a) {b} : Derivation b → Derivation (wal a b)
  | h1 (d h) : Derivation (head1 d h)
  | h2 (d a h) : Derivation (head2 d a h)
  | h3 (h d a) : Derivation (head3 h d a)
  | h4 (h d a) : Derivation (head4 h d a)
  | h5 (d h) : Derivation (head5 d h)
  | h6 (d a h) : Derivation (head6 d a h)
  | r8 (a b c u) : u ≤ a → Derivation (rho8 a b c u)
  | gate (a b c) : c ≠ a → c ≠ b → Derivation (bundle a b c)

theorem pair_bounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b :=
  ⟨cantor_ge_left a b, cantor_ge_right a b⟩

theorem wim_bounds (a b : Nat) : a ≤ wim a b ∧ b ≤ wim a b := by
  have h := pair_bounds a b
  simp only [wim]
  omega

theorem wel_bounds (a b : Nat) : a < wel a b ∧ b < wel a b := by
  have h := pair_bounds a b
  simp only [wel]
  omega

theorem wn_strict (a : Nat) : a < wn a := by
  have h := pair_bounds a 1
  simp only [wn, wim]
  omega

/-! ## Trees give accepted histories -/

theorem history_append {xs ys : List Nat} (hx : ExactHistory xs) (hy : ExactHistory ys) :
    ExactHistory (xs ++ ys) := by
  induction hx with
  | nil => simpa using hy
  | axRule n xs _ hax ih => exact ExactHistory.axRule n _ ih hax
  | mp b c xs _ hb hi ih =>
    exact ExactHistory.mp b c _ ih (List.mem_append_left _ hb) (List.mem_append_left _ hi)
  | gen i b xs _ hb ih => exact ExactHistory.gen i b _ ih (List.mem_append_left _ hb)

theorem provable_ax {n : Nat} (h : ExactAxiom n) : ExactProvable n :=
  ⟨[n], ExactHistory.axRule n [] ExactHistory.nil h, List.mem_singleton_self n⟩

theorem provable_mp {b c : Nat} (hb : ExactProvable b) (hbc : ExactProvable (impCode b c)) :
    ExactProvable c := by
  obtain ⟨xs, hx, hbx⟩ := hb
  obtain ⟨ys, hy, hcy⟩ := hbc
  refine ⟨c :: (xs ++ ys), ExactHistory.mp b c _ (history_append hx hy)
    (List.mem_append_left _ hbx) (List.mem_append_right _ hcy), List.mem_cons_self⟩

theorem provable_gen {b : Nat} (i : Nat) (hb : ExactProvable b) : ExactProvable (allCode i b) := by
  obtain ⟨xs, hx, hbx⟩ := hb
  exact ⟨allCode i b :: xs, ExactHistory.gen i b xs hx hbx, List.mem_cons_self⟩

/-- Every derivation tree yields a history accepted by the machine's checker. -/
theorem Derivation.provable {n : Nat} (d : Derivation n) : ExactProvable n := by
  induction d with
  | mp _ _ ih₁ ih₂ => exact provable_mp ih₁ ih₂
  | all a _ ih => exact provable_gen a ih
  | h1 d h =>
    exact provable_ax (Or.inr ⟨0, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩)
  | h2 d a h =>
    exact provable_ax (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
  | h3 h d a =>
    exact provable_ax (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  | h4 h d a =>
    exact provable_ax (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inl rfl)))⟩)
  | h5 d h =>
    exact provable_ax (Or.inr ⟨0, d, h, 0, (Or.inr (Or.inl rfl))⟩)
  | h6 d a h =>
    exact provable_ax (Or.inr ⟨a, d, h, 0, (Or.inl rfl)⟩)
  | r8 a b c u hu =>
    exact provable_ax (Or.inr ⟨b, a, c, u, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩)))))))⟩)
  | gate a b c hca hcb =>
    exact provable_ax (Or.inr ⟨c, b, a, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcb, hca, rfl⟩)))))))⟩)

end ZF192Support.CKernel
end

section
/-! unit: ZF192Support.Calculus.Generic.RestrictedImplication (from ZF192Support/Calculus/Generic/RestrictedImplication.lean) -/

section

namespace ZF192Support.CKernel.RestrictedImplication

universe u v

/-- A proof interpretation of the restricted implicational axiom and modus ponens. -/
structure Rules {A : Type u} (imp : A → A → A) (le : A → A → Prop)
    (Proof : A → Type v) where
  mp {a b : A} : Proof (imp a b) → Proof a → Proof b
  row (a b c u : A) : le u a →
    Proof (imp (imp (imp c u) a) (imp (imp a c) (imp b c)))
  refl (a : A) : le a a
  boundLeft {u a : A} (b : A) : le u a → le u (imp a b)
  boundRight {u b : A} (a : A) : le u b → le u (imp a b)

variable {A : Type u} {imp : A → A → A} {le : A → A → Prop} {Proof : A → Type v}
variable (rules : Rules imp le Proof)

/- Condensed detachment instantiates two proved formulas and applies modus
   ponens. Intermediate formulas from the derivation cited in
   formalization.yaml guided the search for these steps. -/

def step1 (a b c : A) :
    Proof (imp (imp (imp a b) b) (imp (imp b a) (imp c a))) :=
  rules.row b c a b (rules.refl _)

def step2 (a b c d : A) (h1 : le b c) :
    Proof (imp (imp (imp a b) c) (imp (imp c a) (imp d a))) :=
  rules.row c d a b (h1)

def step3 (a b c d e : A) (h1 : le d a) :
    Proof (imp (imp (imp (imp a b) (imp c b)) (imp b d)) (imp e (imp b d))) :=
  rules.mp
    (step2 rules (imp b d) a (imp (imp a b) (imp c b)) e (rules.boundLeft _ (rules.boundLeft _ (rules.refl _))))
    (step2 rules b d a c (h1))

def step4 (a b c d e f : A) (h1 : le c d) :
    Proof (imp (imp (imp a (imp b c)) (imp (imp d b) (imp e b))) (imp f (imp (imp d b) (imp e b)))) :=
  rules.mp
    (step2 rules (imp (imp d b) (imp e b)) (imp b c) (imp a (imp b c)) f (rules.boundRight _ (rules.refl _)))
    (step3 rules d b e c a (h1))

def step5 (a b c d : A) :
    Proof (imp a (imp (imp (imp b c) b) (imp d b))) :=
  rules.mp
    (step4 rules (imp b (imp b c)) b c (imp b c) d a (rules.boundRight _ (rules.refl _)))
    (step1 rules b (imp b c) d)

def step6 (a b c : A) :
    Proof (imp (imp (imp a b) a) (imp c a)) :=
  rules.mp
    (step5 rules (imp (imp (imp a a) a) (imp (imp a a) (imp a a))) a b c)
    (step1 rules a a a)

def step7 (a b c d : A) :
    Proof (imp (imp (imp a b) (imp b c)) (imp d (imp b c))) :=
  rules.mp
    (step2 rules (imp b c) b (imp a b) d (rules.boundRight _ (rules.refl _)))
    (step6 rules b c a)

def step8 (a b c d e : A) :
    Proof (imp (imp (imp a (imp b c)) (imp d b)) (imp e (imp d b))) :=
  rules.mp
    (step2 rules (imp d b) (imp b c) (imp a (imp b c)) e (rules.boundRight _ (rules.refl _)))
    (step7 rules d b c a)

def step9 (a b c d : A) :
    Proof (imp a (imp (imp (imp (imp b c) d) c) (imp b c))) :=
  rules.mp
    (step8 rules (imp c (imp (imp b c) d)) (imp b c) d (imp (imp (imp b c) d) c) a)
    (step1 rules c (imp (imp b c) d) b)

def step10 (a b c d e f : A) :
    Proof (imp (imp (imp a (imp b c)) (imp d (imp c e))) (imp f (imp d (imp c e)))) :=
  rules.mp
    (step2 rules (imp d (imp c e)) (imp b c) (imp a (imp b c)) f (rules.boundRight _ (rules.refl _)))
    (step8 rules d c e b a)

def step11 (a b c : A) :
    Proof (imp (imp (imp (imp a b) c) b) (imp a b)) :=
  rules.mp
    (step9 rules (imp (imp (imp a a) a) (imp (imp a a) (imp a a))) a b c)
    (step1 rules a a a)

def step12 (a b c d : A) :
    Proof (imp (imp (imp a b) (imp (imp a b) c)) (imp d (imp (imp a b) c))) :=
  rules.mp
    (step2 rules (imp (imp a b) c) b (imp a b) d (rules.boundRight _ (rules.refl _)))
    (step11 rules a b c)

/-- Introduce an antecedent that the conclusion does not use. -/
def k (a b : A) :
    Proof (imp a (imp b a)) :=
  rules.mp
    (step11 rules a (imp b a) a)
    (step6 rules a (imp b a) b)

def step14 (a b c d : A) :
    Proof (imp (imp (imp a (imp b c)) b) (imp d b)) :=
  rules.mp
    (step2 rules b c (imp a (imp b c)) d (rules.boundRight _ (rules.boundRight _ (rules.refl _))))
    (k rules (imp b c) a)

def step15 (a b c : A) :
    Proof (imp a (imp (imp (imp b c) b) b)) :=
  rules.mp
    (step12 rules (imp b c) b b a)
    (step6 rules b c (imp (imp b c) b))

/-- Peirce's law for classical implication. -/
def peirce (a b : A) :
    Proof (imp (imp (imp a b) a) a) :=
  rules.mp
    (step15 rules (imp (imp (imp a a) a) (imp (imp a a) (imp a a))) a b)
    (step1 rules a a a)

def step17 (a b c : A) :
    Proof (imp (imp a (imp a b)) (imp c (imp a b))) :=
  rules.mp
    (step1 rules (imp a b) a c)
    (peirce rules a b)

def step18 (a b c : A) :
    Proof (imp a (imp (imp b (imp b c)) (imp b c))) :=
  rules.mp
    (step12 rules b (imp b c) (imp b c) a)
    (step17 rules b c (imp b (imp b c)))

def step19 (a b : A) :
    Proof (imp (imp a (imp a b)) (imp a b)) :=
  rules.mp
    (step18 rules (imp (imp (imp a a) a) (imp (imp a a) (imp a a))) a b)
    (step1 rules a a a)

def step20 (a b c : A) :
    Proof (imp (imp (imp a (imp b c)) b) b) :=
  rules.mp
    (step19 rules (imp (imp a (imp b c)) b) b)
    (step14 rules a b c (imp (imp a (imp b c)) b))

def step21 (a b c d : A) :
    Proof (imp (imp a (imp b (imp a c))) (imp d (imp b (imp a c)))) :=
  rules.mp
    (step1 rules (imp b (imp a c)) a d)
    (step20 rules b a c)

def step22 (a b c : A) :
    Proof (imp (imp a (imp b (imp a c))) (imp b (imp a c))) :=
  rules.mp
    (step19 rules (imp a (imp b (imp a c))) (imp b (imp a c)))
    (step21 rules a b c (imp a (imp b (imp a c))))

def step23 (a b c : A) (h1 : le c a) :
    Proof (imp (imp a b) (imp (imp (imp b c) a) b)) :=
  rules.mp
    (step22 rules (imp (imp b c) a) (imp a b) b)
    (step2 rules b c a (imp (imp b c) a) (h1))

def step24 (a b c d : A) (h1 : le d (imp b (imp b c))) :
    Proof (imp (imp (imp (imp a (imp b c)) d) (imp b (imp b c))) (imp a (imp b c))) :=
  rules.mp
    (step23 rules (imp b (imp b c)) (imp a (imp b c)) d (h1))
    (step17 rules b c a)

def step25 (a b c d : A) :
    Proof (imp a (imp (imp (imp b c) d) (imp c d))) :=
  rules.mp
    (step10 rules (imp d (imp b c)) b c (imp (imp b c) d) d a)
    (step1 rules d (imp b c) c)

def step26 (a b c : A) :
    Proof (imp (imp (imp a b) c) (imp b c)) :=
  rules.mp
    (step25 rules (imp (imp (imp a a) a) (imp (imp a a) (imp a a))) a b c)
    (step1 rules a a a)

def step27 (a b c : A) :
    Proof (imp a (imp (imp a b) (imp c b))) :=
  rules.mp
    (step26 rules (imp b a) a (imp (imp a b) (imp c b)))
    (step1 rules b a c)

def step28 (a b c : A) :
    Proof (imp a (imp b (imp c a))) :=
  rules.mp
    (step26 rules c a (imp b (imp c a)))
    (k rules (imp c a) b)

def step29 (a b c d : A) (h1 : le d c) :
    Proof (imp (imp (imp (imp a (imp b c)) d) c) (imp a (imp b c))) :=
  rules.mp
    (step23 rules c (imp a (imp b c)) d (h1))
    (step28 rules c a b)

def step30 (a b c d e : A) :
    Proof (imp (imp (imp (imp (imp a b) c) (imp d c)) a) (imp e a)) :=
  rules.mp
    (step2 rules a b (imp (imp (imp a b) c) (imp d c)) e
      (rules.boundLeft _ (rules.boundLeft _ (rules.boundRight _ (rules.refl _)))))
    (step27 rules (imp a b) c d)

def step31 (a b c d : A) (h1 : le d a) :
    Proof (imp (imp (imp (imp (imp a b) (imp c b)) d) a) (imp (imp a b) (imp c b))) :=
  rules.mp
    (step23 rules a (imp (imp a b) (imp c b)) d (h1))
    (step27 rules a b c)

def step32 (a b c d : A) :
    Proof (imp (imp (imp (imp (imp a b) c) (imp d c)) a) a) :=
  rules.mp
    (step19 rules (imp (imp (imp (imp a b) c) (imp d c)) a) a)
    (step30 rules a b c d (imp (imp (imp (imp a b) c) (imp d c)) a))

def step33 (a b c d e : A) :
    Proof (imp (imp a (imp (imp (imp a b) c) (imp d c))) (imp e (imp (imp (imp a b) c) (imp d c)))) :=
  rules.mp
    (step1 rules (imp (imp (imp a b) c) (imp d c)) a e)
    (step32 rules a b c d)

def step34 (a b c d e f : A) :
    Proof (imp (imp (imp a (imp (imp (imp b c) d) (imp e d))) b) (imp f b)) :=
  rules.mp
    (step2 rules b (imp (imp (imp b c) d) (imp e d)) (imp a (imp (imp (imp b c) d) (imp e d))) f
      (rules.boundRight _ (rules.refl _)))
    (step33 rules b c d e a)

def step35 (a b c d e : A) :
    Proof (imp (imp (imp a (imp (imp (imp b c) d) (imp e d))) b) b) :=
  rules.mp
    (step19 rules (imp (imp a (imp (imp (imp b c) d) (imp e d))) b) b)
    (step34 rules a b c d e (imp (imp a (imp (imp (imp b c) d) (imp e d))) b))

def step36 (a b c d : A) :
    Proof (imp (imp a (imp b c)) (imp (imp (imp a d) c) (imp b c))) :=
  rules.mp
    (step31 rules a (imp b c) (imp (imp a d) c) a (rules.refl _))
    (step35 rules (imp a (imp b c)) a d c b)

def step37 (a b c d : A) :
    Proof (imp (imp (imp a b) (imp c d)) (imp (imp a d) (imp c d))) :=
  rules.mp
    (step36 rules a (imp a d) (imp c d) b)
    (step27 rules a d c)

def step38 (a b c d : A) :
    Proof (imp a (imp b (imp (imp a c) (imp d c)))) :=
  rules.mp
    (step29 rules a b (imp (imp a c) (imp d c)) (imp d c) (rules.boundRight _ (rules.refl _)))
    (step37 rules a (imp b (imp (imp a c) (imp d c))) d c)

def step39 (a b : A) :
    Proof (imp a (imp (imp a b) b)) :=
  rules.mp
    (step24 rules a (imp a b) b (imp (imp a b) b) (rules.boundRight _ (rules.refl _)))
    (step37 rules a (imp (imp a b) b) (imp a b) b)

def step40 (a b c : A) :
    Proof (imp a (imp (imp (imp b a) c) c)) :=
  rules.mp
    (step26 rules b a (imp (imp (imp b a) c) c))
    (step39 rules (imp b a) c)

def step41 (a b c : A) :
    Proof (imp (imp (imp a b) c) (imp (imp a c) c)) :=
  rules.mp
    (step36 rules a (imp a c) c b)
    (step39 rules a c)

def step42 (a b c d : A) :
    Proof (imp (imp (imp a b) c) (imp (imp (imp d a) c) c)) :=
  rules.mp
    (step36 rules a (imp (imp d a) c) c b)
    (step40 rules a d c)

def step43 (a b c d : A) :
    Proof (imp (imp a b) (imp (imp (imp c (imp a d)) b) b)) :=
  rules.mp
    (step37 rules a d (imp (imp c (imp a d)) b) b)
    (step40 rules (imp a d) c b)

def step44 (a b c d : A) :
    Proof (imp (imp a (imp b (imp c (imp a d)))) (imp b (imp c (imp a d)))) :=
  rules.mp
    (step41 rules a (imp c (imp a d)) (imp b (imp c (imp a d))))
    (step21 rules a c d b)

def step45 (a b c : A) :
    Proof (imp (imp a (imp (imp (imp a b) c) c)) (imp (imp (imp a b) c) c)) :=
  rules.mp
    (step41 rules a b (imp (imp (imp a b) c) c))
    (step39 rules (imp a b) c)

def step46 (a b c : A) :
    Proof (imp (imp (imp (imp a b) (imp a c)) b) b) :=
  rules.mp
    (step45 rules (imp a b) (imp a c) b)
    (step43 rules a b (imp a b) c)

def step47 (a b c d : A) :
    Proof (imp (imp (imp a (imp (imp b c) (imp b d))) c) c) :=
  rules.mp
    (step42 rules (imp (imp b c) (imp b d)) c c a)
    (step46 rules b c d)

def step48 (a b c : A) :
    Proof (imp (imp a (imp b c)) (imp (imp b a) (imp b c))) :=
  rules.mp
    (step31 rules a (imp b c) (imp b a) a (rules.refl _))
    (step47 rules (imp a (imp b c)) b a c)

def step49 (a b c d : A) :
    Proof (imp (imp a b) (imp a (imp (imp b c) (imp d c)))) :=
  rules.mp
    (step48 rules b a (imp (imp b c) (imp d c)))
    (step38 rules b a c d)

def step50 (a b c d : A) :
    Proof (imp a (imp (imp (imp (imp a b) b) c) (imp d c))) :=
  rules.mp
    (step49 rules a (imp (imp a b) b) c d)
    (step39 rules a b)

def step51 (a b c : A) :
    Proof (imp (imp (imp (imp a b) b) c) (imp a c)) :=
  rules.mp
    (step22 rules a (imp (imp (imp a b) b) c) c)
    (step50 rules a b c a)

def step52 (a b c d : A) :
    Proof (imp a (imp (imp a b) (imp (imp b c) (imp d c)))) :=
  rules.mp
    (step51 rules a b (imp (imp a b) (imp (imp b c) (imp d c))))
    (step49 rules (imp a b) b c d)

/-- Compose two implications. -/
def composition (a b c : A) :
    Proof (imp (imp a b) (imp (imp b c) (imp a c))) :=
  rules.mp
    (step44 rules a (imp a b) (imp b c) c)
    (step52 rules a b c a)

def step54 (a b c d : A) :
    Proof (imp (imp (imp (imp a b) (imp c b)) d) (imp (imp c a) d)) :=
  rules.mp
    (composition rules (imp c a) (imp (imp a b) (imp c b)) d)
    (composition rules c a b)

def step55 (a b c : A) :
    Proof (imp (imp a b) (imp (imp a (imp b c)) (imp a c))) :=
  rules.mp
    (step54 rules b c a (imp (imp a (imp b c)) (imp a c)))
    (step48 rules (imp b c) a c)

/-- Exchange two antecedents. -/
def exchange (a b c : A) :
    Proof (imp (imp a (imp b c)) (imp b (imp a c))) :=
  rules.mp
    (step54 rules (imp b c) c a (imp b (imp a c)))
    (step51 rules b c (imp a c))

/-- Distribute a common antecedent through modus ponens. -/
def s (a b c : A) :
    Proof (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) :=
  rules.mp
    (exchange rules (imp a b) (imp a (imp b c)) (imp a c))
    (step55 rules a b c)

/-- Prefix the same antecedent on both sides of a proved implication. -/
def liftRight {a b : A} (h : Proof (imp a b)) (x : A) :
    Proof (imp (imp x a) (imp x b)) :=
  let swap := rules.mp (exchange rules (imp x a) (imp a b) (imp x b))
    (composition rules x a b)
  rules.mp swap h

/-- Peirce's law and composition give the unrestricted schema. -/
def rho8All (a b c u : A) :
    Proof (imp (imp (imp c u) a) (imp (imp a c) (imp b c))) :=
  let finish := rules.mp
    (rules.mp (composition rules (imp (imp c u) c) c (imp b c)) (peirce rules c u))
    (k rules c b)
  let lifted := liftRight rules (liftRight rules finish (imp a c)) (imp (imp c u) a)
  rules.mp lifted (composition rules (imp c u) a c)

end ZF192Support.CKernel.RestrictedImplication
end


