-- Prove2me | Definitions.hex_3e.hex_bf.Def_ZF209Chunk40_g2u
-- name    : ZF209Chunk40_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:25:03.270687+00:00
-- url     : https://prove2.me/theorems/3ebfc8fb-3edc-5855-b148-549c06c29ff2
-- title:
--   ZF209Chunk40_g2u
-- statement:
--   ZF209Chunk40_g2u is a chunk in the ZF209 exact-theory development, the 40 successor in the cont-26 topo importing only the published Def_ZF209Chunk23_g2u module (plus Std and Mathlib.Data.List.Basic). It develops derivations in the machine calculus and the kernel files adapted from PA196 required for the 209-stage construction.

module

public import Definitions.hex_de.hex_01.Def_ZF209Chunk23_g2u
public import Std
public import Mathlib.Data.List.Basic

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
/-! unit: GateValuations (from ProofSources/GateValuations.lean) -/
section
namespace C209Soundness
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

end C209Soundness
end

section
/-! unit: GateSoundness (from ProofSources/GateSoundness.lean) -/
/- Semantic gate components. No ZF formalism/proof transformation is asserted here.
   The empty/singleton and hull-representability hypotheses remain explicit. -/
section
namespace C209Soundness
universe u
variable {α : Type u}

end C209Soundness
end

section
/-! unit: LiteralGate (from ProofSources/LiteralGate.lean) -/
section
namespace C209Soundness
universe u
variable {α : Type u}

end C209Soundness
end

section
/-! unit: ExactGateSemantics (from ProofSources/ExactGateSemantics.lean) -/
section
namespace C209Soundness
universe u
variable {α : Type u}
def pointedGateCode (a d h : Nat) : Nat :=
  (impCode (impCode (impCode (eqCode h d) (allCode a (eqCode h d))) (impCode (impCode (memCode h d) (allCode a (memCode h d))) (allCode a (impCode (allCode h (impCode (memCode h a) (impCode (allCode d (impCode a (impCode (allCode d (impCode (allCode a (impCode (memCode a d) (memCode a h))) (allCode h (impCode a (impCode (allCode h (impCode a (impCode (memCode h a) 1))) 1))))) 1))) 1))) (impCode (impCode a (memCode h a)) 1))))) 1)

end C209Soundness
end

section
/-! unit: ExactHistorySoundness (from ProofSources/ExactHistorySoundness.lean) -/
section
namespace C209Soundness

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

end C209Soundness
end

section
/-! unit: CKernel.Basic (from ProofSources/CKernel/Basic.lean) -/
section
/-! # Derivations in the machine's calculus

The machine searches the numeric calculus `C209Soundness.ExactHistory`. This file
gives the same calculus as derivation trees, in the notation of PA196's logic
kernel (the two calculi share codes, heads and the restricted propositional
axiom; only the gate body differs), and proves that every tree yields an accepted
history. The kernel files that follow are adapted from PA196. -/
namespace ZF209.CKernel
open C209Soundness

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

end ZF209.CKernel
end

section
/-! unit: CKernel.RestrictedImplication (from ProofSources/CKernel/RestrictedImplication.lean) -/

section

namespace ZF209.CKernel.RestrictedImplication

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
local infixr:60 " ⟹ " => imp

/- Condensed detachment instantiates two proved formulas and applies modus
   ponens. Intermediate formulas from the derivation cited in
   formalization.yaml guided the search for these steps. -/

def step1 (a b c : A) :
    Proof (((a ⟹ b) ⟹ b) ⟹ (b ⟹ a) ⟹ c ⟹ a) :=
  rules.row b c a b (rules.refl _)

def step2 (a b c d : A) (h1 : le b c) :
    Proof (((a ⟹ b) ⟹ c) ⟹ (c ⟹ a) ⟹ d ⟹ a) :=
  rules.row c d a b (h1)

def step3 (a b c d e : A) (h1 : le d a) :
    Proof ((((a ⟹ b) ⟹ c ⟹ b) ⟹ b ⟹ d) ⟹ e ⟹ b ⟹ d) :=
  rules.mp
    (step2 rules (b ⟹ d) a ((a ⟹ b) ⟹ c ⟹ b) e (rules.boundLeft _ (rules.boundLeft _ (rules.refl _))))
    (step2 rules b d a c (h1))

def step4 (a b c d e f : A) (h1 : le c d) :
    Proof (((a ⟹ b ⟹ c) ⟹ (d ⟹ b) ⟹ e ⟹ b) ⟹ f ⟹ (d ⟹ b) ⟹ e ⟹ b) :=
  rules.mp
    (step2 rules ((d ⟹ b) ⟹ e ⟹ b) (b ⟹ c) (a ⟹ b ⟹ c) f (rules.boundRight _ (rules.refl _)))
    (step3 rules d b e c a (h1))

def step5 (a b c d : A) :
    Proof (a ⟹ ((b ⟹ c) ⟹ b) ⟹ d ⟹ b) :=
  rules.mp
    (step4 rules (b ⟹ b ⟹ c) b c (b ⟹ c) d a (rules.boundRight _ (rules.refl _)))
    (step1 rules b (b ⟹ c) d)

def step6 (a b c : A) :
    Proof (((a ⟹ b) ⟹ a) ⟹ c ⟹ a) :=
  rules.mp
    (step5 rules (((a ⟹ a) ⟹ a) ⟹ (a ⟹ a) ⟹ a ⟹ a) a b c)
    (step1 rules a a a)

def step7 (a b c d : A) :
    Proof (((a ⟹ b) ⟹ b ⟹ c) ⟹ d ⟹ b ⟹ c) :=
  rules.mp
    (step2 rules (b ⟹ c) b (a ⟹ b) d (rules.boundRight _ (rules.refl _)))
    (step6 rules b c a)

def step8 (a b c d e : A) :
    Proof (((a ⟹ b ⟹ c) ⟹ d ⟹ b) ⟹ e ⟹ d ⟹ b) :=
  rules.mp
    (step2 rules (d ⟹ b) (b ⟹ c) (a ⟹ b ⟹ c) e (rules.boundRight _ (rules.refl _)))
    (step7 rules d b c a)

def step9 (a b c d : A) :
    Proof (a ⟹ (((b ⟹ c) ⟹ d) ⟹ c) ⟹ b ⟹ c) :=
  rules.mp
    (step8 rules (c ⟹ (b ⟹ c) ⟹ d) (b ⟹ c) d (((b ⟹ c) ⟹ d) ⟹ c) a)
    (step1 rules c ((b ⟹ c) ⟹ d) b)

def step10 (a b c d e f : A) :
    Proof (((a ⟹ b ⟹ c) ⟹ d ⟹ c ⟹ e) ⟹ f ⟹ d ⟹ c ⟹ e) :=
  rules.mp
    (step2 rules (d ⟹ c ⟹ e) (b ⟹ c) (a ⟹ b ⟹ c) f (rules.boundRight _ (rules.refl _)))
    (step8 rules d c e b a)

def step11 (a b c : A) :
    Proof ((((a ⟹ b) ⟹ c) ⟹ b) ⟹ a ⟹ b) :=
  rules.mp
    (step9 rules (((a ⟹ a) ⟹ a) ⟹ (a ⟹ a) ⟹ a ⟹ a) a b c)
    (step1 rules a a a)

def step12 (a b c d : A) :
    Proof (((a ⟹ b) ⟹ (a ⟹ b) ⟹ c) ⟹ d ⟹ (a ⟹ b) ⟹ c) :=
  rules.mp
    (step2 rules ((a ⟹ b) ⟹ c) b (a ⟹ b) d (rules.boundRight _ (rules.refl _)))
    (step11 rules a b c)

/-- Introduce an antecedent that the conclusion does not use. -/
def k (a b : A) :
    Proof (a ⟹ b ⟹ a) :=
  rules.mp
    (step11 rules a (b ⟹ a) a)
    (step6 rules a (b ⟹ a) b)

def step14 (a b c d : A) :
    Proof (((a ⟹ b ⟹ c) ⟹ b) ⟹ d ⟹ b) :=
  rules.mp
    (step2 rules b c (a ⟹ b ⟹ c) d (rules.boundRight _ (rules.boundRight _ (rules.refl _))))
    (k rules (b ⟹ c) a)

def step15 (a b c : A) :
    Proof (a ⟹ ((b ⟹ c) ⟹ b) ⟹ b) :=
  rules.mp
    (step12 rules (b ⟹ c) b b a)
    (step6 rules b c ((b ⟹ c) ⟹ b))

/-- Peirce's law for classical implication. -/
def peirce (a b : A) :
    Proof (((a ⟹ b) ⟹ a) ⟹ a) :=
  rules.mp
    (step15 rules (((a ⟹ a) ⟹ a) ⟹ (a ⟹ a) ⟹ a ⟹ a) a b)
    (step1 rules a a a)

def step17 (a b c : A) :
    Proof ((a ⟹ a ⟹ b) ⟹ c ⟹ a ⟹ b) :=
  rules.mp
    (step1 rules (a ⟹ b) a c)
    (peirce rules a b)

def step18 (a b c : A) :
    Proof (a ⟹ (b ⟹ b ⟹ c) ⟹ b ⟹ c) :=
  rules.mp
    (step12 rules b (b ⟹ c) (b ⟹ c) a)
    (step17 rules b c (b ⟹ b ⟹ c))

def step19 (a b : A) :
    Proof ((a ⟹ a ⟹ b) ⟹ a ⟹ b) :=
  rules.mp
    (step18 rules (((a ⟹ a) ⟹ a) ⟹ (a ⟹ a) ⟹ a ⟹ a) a b)
    (step1 rules a a a)

def step20 (a b c : A) :
    Proof (((a ⟹ b ⟹ c) ⟹ b) ⟹ b) :=
  rules.mp
    (step19 rules ((a ⟹ b ⟹ c) ⟹ b) b)
    (step14 rules a b c ((a ⟹ b ⟹ c) ⟹ b))

def step21 (a b c d : A) :
    Proof ((a ⟹ b ⟹ a ⟹ c) ⟹ d ⟹ b ⟹ a ⟹ c) :=
  rules.mp
    (step1 rules (b ⟹ a ⟹ c) a d)
    (step20 rules b a c)

def step22 (a b c : A) :
    Proof ((a ⟹ b ⟹ a ⟹ c) ⟹ b ⟹ a ⟹ c) :=
  rules.mp
    (step19 rules (a ⟹ b ⟹ a ⟹ c) (b ⟹ a ⟹ c))
    (step21 rules a b c (a ⟹ b ⟹ a ⟹ c))

def step23 (a b c : A) (h1 : le c a) :
    Proof ((a ⟹ b) ⟹ ((b ⟹ c) ⟹ a) ⟹ b) :=
  rules.mp
    (step22 rules ((b ⟹ c) ⟹ a) (a ⟹ b) b)
    (step2 rules b c a ((b ⟹ c) ⟹ a) (h1))

def step24 (a b c d : A) (h1 : le d (b ⟹ b ⟹ c)) :
    Proof ((((a ⟹ b ⟹ c) ⟹ d) ⟹ b ⟹ b ⟹ c) ⟹ a ⟹ b ⟹ c) :=
  rules.mp
    (step23 rules (b ⟹ b ⟹ c) (a ⟹ b ⟹ c) d (h1))
    (step17 rules b c a)

def step25 (a b c d : A) :
    Proof (a ⟹ ((b ⟹ c) ⟹ d) ⟹ c ⟹ d) :=
  rules.mp
    (step10 rules (d ⟹ b ⟹ c) b c ((b ⟹ c) ⟹ d) d a)
    (step1 rules d (b ⟹ c) c)

def step26 (a b c : A) :
    Proof (((a ⟹ b) ⟹ c) ⟹ b ⟹ c) :=
  rules.mp
    (step25 rules (((a ⟹ a) ⟹ a) ⟹ (a ⟹ a) ⟹ a ⟹ a) a b c)
    (step1 rules a a a)

def step27 (a b c : A) :
    Proof (a ⟹ (a ⟹ b) ⟹ c ⟹ b) :=
  rules.mp
    (step26 rules (b ⟹ a) a ((a ⟹ b) ⟹ c ⟹ b))
    (step1 rules b a c)

def step28 (a b c : A) :
    Proof (a ⟹ b ⟹ c ⟹ a) :=
  rules.mp
    (step26 rules c a (b ⟹ c ⟹ a))
    (k rules (c ⟹ a) b)

def step29 (a b c d : A) (h1 : le d c) :
    Proof ((((a ⟹ b ⟹ c) ⟹ d) ⟹ c) ⟹ a ⟹ b ⟹ c) :=
  rules.mp
    (step23 rules c (a ⟹ b ⟹ c) d (h1))
    (step28 rules c a b)

def step30 (a b c d e : A) :
    Proof (((((a ⟹ b) ⟹ c) ⟹ d ⟹ c) ⟹ a) ⟹ e ⟹ a) :=
  rules.mp
    (step2 rules a b (((a ⟹ b) ⟹ c) ⟹ d ⟹ c) e
      (rules.boundLeft _ (rules.boundLeft _ (rules.boundRight _ (rules.refl _)))))
    (step27 rules (a ⟹ b) c d)

def step31 (a b c d : A) (h1 : le d a) :
    Proof (((((a ⟹ b) ⟹ c ⟹ b) ⟹ d) ⟹ a) ⟹ (a ⟹ b) ⟹ c ⟹ b) :=
  rules.mp
    (step23 rules a ((a ⟹ b) ⟹ c ⟹ b) d (h1))
    (step27 rules a b c)

def step32 (a b c d : A) :
    Proof (((((a ⟹ b) ⟹ c) ⟹ d ⟹ c) ⟹ a) ⟹ a) :=
  rules.mp
    (step19 rules ((((a ⟹ b) ⟹ c) ⟹ d ⟹ c) ⟹ a) a)
    (step30 rules a b c d ((((a ⟹ b) ⟹ c) ⟹ d ⟹ c) ⟹ a))

def step33 (a b c d e : A) :
    Proof ((a ⟹ ((a ⟹ b) ⟹ c) ⟹ d ⟹ c) ⟹ e ⟹ ((a ⟹ b) ⟹ c) ⟹ d ⟹ c) :=
  rules.mp
    (step1 rules (((a ⟹ b) ⟹ c) ⟹ d ⟹ c) a e)
    (step32 rules a b c d)

def step34 (a b c d e f : A) :
    Proof (((a ⟹ ((b ⟹ c) ⟹ d) ⟹ e ⟹ d) ⟹ b) ⟹ f ⟹ b) :=
  rules.mp
    (step2 rules b (((b ⟹ c) ⟹ d) ⟹ e ⟹ d) (a ⟹ ((b ⟹ c) ⟹ d) ⟹ e ⟹ d) f
      (rules.boundRight _ (rules.refl _)))
    (step33 rules b c d e a)

def step35 (a b c d e : A) :
    Proof (((a ⟹ ((b ⟹ c) ⟹ d) ⟹ e ⟹ d) ⟹ b) ⟹ b) :=
  rules.mp
    (step19 rules ((a ⟹ ((b ⟹ c) ⟹ d) ⟹ e ⟹ d) ⟹ b) b)
    (step34 rules a b c d e ((a ⟹ ((b ⟹ c) ⟹ d) ⟹ e ⟹ d) ⟹ b))

def step36 (a b c d : A) :
    Proof ((a ⟹ b ⟹ c) ⟹ ((a ⟹ d) ⟹ c) ⟹ b ⟹ c) :=
  rules.mp
    (step31 rules a (b ⟹ c) ((a ⟹ d) ⟹ c) a (rules.refl _))
    (step35 rules (a ⟹ b ⟹ c) a d c b)

def step37 (a b c d : A) :
    Proof (((a ⟹ b) ⟹ c ⟹ d) ⟹ (a ⟹ d) ⟹ c ⟹ d) :=
  rules.mp
    (step36 rules a (a ⟹ d) (c ⟹ d) b)
    (step27 rules a d c)

def step38 (a b c d : A) :
    Proof (a ⟹ b ⟹ (a ⟹ c) ⟹ d ⟹ c) :=
  rules.mp
    (step29 rules a b ((a ⟹ c) ⟹ d ⟹ c) (d ⟹ c) (rules.boundRight _ (rules.refl _)))
    (step37 rules a (b ⟹ (a ⟹ c) ⟹ d ⟹ c) d c)

def step39 (a b : A) :
    Proof (a ⟹ (a ⟹ b) ⟹ b) :=
  rules.mp
    (step24 rules a (a ⟹ b) b ((a ⟹ b) ⟹ b) (rules.boundRight _ (rules.refl _)))
    (step37 rules a ((a ⟹ b) ⟹ b) (a ⟹ b) b)

def step40 (a b c : A) :
    Proof (a ⟹ ((b ⟹ a) ⟹ c) ⟹ c) :=
  rules.mp
    (step26 rules b a (((b ⟹ a) ⟹ c) ⟹ c))
    (step39 rules (b ⟹ a) c)

def step41 (a b c : A) :
    Proof (((a ⟹ b) ⟹ c) ⟹ (a ⟹ c) ⟹ c) :=
  rules.mp
    (step36 rules a (a ⟹ c) c b)
    (step39 rules a c)

def step42 (a b c d : A) :
    Proof (((a ⟹ b) ⟹ c) ⟹ ((d ⟹ a) ⟹ c) ⟹ c) :=
  rules.mp
    (step36 rules a ((d ⟹ a) ⟹ c) c b)
    (step40 rules a d c)

def step43 (a b c d : A) :
    Proof ((a ⟹ b) ⟹ ((c ⟹ a ⟹ d) ⟹ b) ⟹ b) :=
  rules.mp
    (step37 rules a d ((c ⟹ a ⟹ d) ⟹ b) b)
    (step40 rules (a ⟹ d) c b)

def step44 (a b c d : A) :
    Proof ((a ⟹ b ⟹ c ⟹ a ⟹ d) ⟹ b ⟹ c ⟹ a ⟹ d) :=
  rules.mp
    (step41 rules a (c ⟹ a ⟹ d) (b ⟹ c ⟹ a ⟹ d))
    (step21 rules a c d b)

def step45 (a b c : A) :
    Proof ((a ⟹ ((a ⟹ b) ⟹ c) ⟹ c) ⟹ ((a ⟹ b) ⟹ c) ⟹ c) :=
  rules.mp
    (step41 rules a b (((a ⟹ b) ⟹ c) ⟹ c))
    (step39 rules (a ⟹ b) c)

def step46 (a b c : A) :
    Proof ((((a ⟹ b) ⟹ a ⟹ c) ⟹ b) ⟹ b) :=
  rules.mp
    (step45 rules (a ⟹ b) (a ⟹ c) b)
    (step43 rules a b (a ⟹ b) c)

def step47 (a b c d : A) :
    Proof (((a ⟹ (b ⟹ c) ⟹ b ⟹ d) ⟹ c) ⟹ c) :=
  rules.mp
    (step42 rules ((b ⟹ c) ⟹ b ⟹ d) c c a)
    (step46 rules b c d)

def step48 (a b c : A) :
    Proof ((a ⟹ b ⟹ c) ⟹ (b ⟹ a) ⟹ b ⟹ c) :=
  rules.mp
    (step31 rules a (b ⟹ c) (b ⟹ a) a (rules.refl _))
    (step47 rules (a ⟹ b ⟹ c) b a c)

def step49 (a b c d : A) :
    Proof ((a ⟹ b) ⟹ a ⟹ (b ⟹ c) ⟹ d ⟹ c) :=
  rules.mp
    (step48 rules b a ((b ⟹ c) ⟹ d ⟹ c))
    (step38 rules b a c d)

def step50 (a b c d : A) :
    Proof (a ⟹ (((a ⟹ b) ⟹ b) ⟹ c) ⟹ d ⟹ c) :=
  rules.mp
    (step49 rules a ((a ⟹ b) ⟹ b) c d)
    (step39 rules a b)

def step51 (a b c : A) :
    Proof ((((a ⟹ b) ⟹ b) ⟹ c) ⟹ a ⟹ c) :=
  rules.mp
    (step22 rules a (((a ⟹ b) ⟹ b) ⟹ c) c)
    (step50 rules a b c a)

def step52 (a b c d : A) :
    Proof (a ⟹ (a ⟹ b) ⟹ (b ⟹ c) ⟹ d ⟹ c) :=
  rules.mp
    (step51 rules a b ((a ⟹ b) ⟹ (b ⟹ c) ⟹ d ⟹ c))
    (step49 rules (a ⟹ b) b c d)

/-- Compose two implications. -/
def composition (a b c : A) :
    Proof ((a ⟹ b) ⟹ (b ⟹ c) ⟹ a ⟹ c) :=
  rules.mp
    (step44 rules a (a ⟹ b) (b ⟹ c) c)
    (step52 rules a b c a)

def step54 (a b c d : A) :
    Proof ((((a ⟹ b) ⟹ c ⟹ b) ⟹ d) ⟹ (c ⟹ a) ⟹ d) :=
  rules.mp
    (composition rules (c ⟹ a) ((a ⟹ b) ⟹ c ⟹ b) d)
    (composition rules c a b)

def step55 (a b c : A) :
    Proof ((a ⟹ b) ⟹ (a ⟹ b ⟹ c) ⟹ a ⟹ c) :=
  rules.mp
    (step54 rules b c a ((a ⟹ b ⟹ c) ⟹ a ⟹ c))
    (step48 rules (b ⟹ c) a c)

/-- Exchange two antecedents. -/
def exchange (a b c : A) :
    Proof ((a ⟹ b ⟹ c) ⟹ b ⟹ a ⟹ c) :=
  rules.mp
    (step54 rules (b ⟹ c) c a (b ⟹ a ⟹ c))
    (step51 rules b c (a ⟹ c))

/-- Distribute a common antecedent through modus ponens. -/
def s (a b c : A) :
    Proof ((a ⟹ b ⟹ c) ⟹ (a ⟹ b) ⟹ a ⟹ c) :=
  rules.mp
    (exchange rules (a ⟹ b) (a ⟹ b ⟹ c) (a ⟹ c))
    (step55 rules a b c)

/-- Prefix the same antecedent on both sides of a proved implication. -/
def liftRight {a b : A} (h : Proof (a ⟹ b)) (x : A) :
    Proof ((x ⟹ a) ⟹ x ⟹ b) :=
  let swap := rules.mp (exchange rules (x ⟹ a) (a ⟹ b) (x ⟹ b))
    (composition rules x a b)
  rules.mp swap h

/-- Peirce's law and composition give the unrestricted schema. -/
def rho8All (a b c u : A) :
    Proof (((c ⟹ u) ⟹ a) ⟹ (a ⟹ c) ⟹ b ⟹ c) :=
  let finish := rules.mp
    (rules.mp (composition rules ((c ⟹ u) ⟹ c) c (b ⟹ c)) (peirce rules c u))
    (k rules c b)
  let lifted := liftRight rules (liftRight rules finish (a ⟹ c)) ((c ⟹ u) ⟹ a)
  rules.mp lifted (composition rules (c ⟹ u) a c)

end ZF209.CKernel.RestrictedImplication
end

section
/-! unit: CKernel.ImplicationBasis (from ProofSources/CKernel/ImplicationBasis.lean) -/
section

/-! Interpret the restricted implication basis in the PA196 source calculus. -/
namespace ZF209.CKernel.Dominated
set_option autoImplicit false

abbrev below := Nat.le

def mp (a b : Nat) (major : Derivation (wim a b)) (minor : Derivation a) :
    Derivation b := .mp minor major
def row (a b c u : Nat) (h : u ≤ a) : Derivation (rho8 a b c u) :=
  .r8 a b c u h
theorem refl (a : Nat) : a ≤ a := Nat.le_refl a
theorem le_l {u x : Nat} (y : Nat) (h : u ≤ x) : u ≤ wim x y := by
  have hp := pair_bounds x y
  simp only [wim]
  omega
theorem le_r {u y : Nat} (x : Nat) (h : u ≤ y) : u ≤ wim x y := by
  have hp := pair_bounds x y
  simp only [wim]
  omega

def rules : ZF209.CKernel.RestrictedImplication.Rules wim (· ≤ ·) Derivation where
  mp := fun {a b} => mp a b
  row := row
  refl := refl
  boundLeft := le_l
  boundRight := le_r

def rho8_all (a b c u : Nat) :
    Derivation (rho8 a b c u) :=
  ZF209.CKernel.RestrictedImplication.rho8All rules a b c u

def composition (a b c : Nat) :
    Derivation (wim (wim a b) (wim (wim b c) (wim a c))) :=
  ZF209.CKernel.RestrictedImplication.composition rules a b c

def exchange (a b c : Nat) :
    Derivation (wim (wim a (wim b c)) (wim b (wim a c))) :=
  ZF209.CKernel.RestrictedImplication.exchange rules a b c

def k (a b : Nat) :
    Derivation (wim a (wim b a)) :=
  ZF209.CKernel.RestrictedImplication.k rules a b

def peirce (a b : Nat) :
    Derivation (wim (wim (wim a b) a) a) :=
  ZF209.CKernel.RestrictedImplication.peirce rules a b

def s (a b c : Nat) :
    Derivation (wim (wim a (wim b c)) (wim (wim a b) (wim a c))) :=
  ZF209.CKernel.RestrictedImplication.s rules a b c

def lift_right (a b : Nat) (hab : Derivation (wim a b)) (x : Nat) :
    Derivation (wim (wim x a) (wim x b)) :=
  ZF209.CKernel.RestrictedImplication.liftRight rules hab x

end ZF209.CKernel.Dominated
end

section
/-! unit: CKernel.Logic (from ProofSources/CKernel/Logic.lean) -/
section
/-! # A portable first-order calculus over an abstract code algebra

`Logic X` packages a provability predicate on a type of codes `X` closed under
modus ponens, generalization, the propositional axioms K, S and Peirce, and the
quantifier axioms: distribution, commutation and `∃x∀x a → a`. Every lemma here
is a fixed proof scheme whose parameters range over `X`, so it holds for
nonstandard codes as well. `EqLogic X` adds the equality witness `∃x (y = x)`,
vacuity of atoms in labels they do not mention, and congruence of atoms under
primitive equality. -/
namespace ZF209.CKernel.Generic

universe u

/-- The code constructors. `all x a` quantifies label `x` in `a`. -/
structure Codes (X : Type u) where
  imp : X → X → X
  mem : X → X → X
  eq : X → X → X
  all : X → X → X
  bot : X

namespace Codes
variable {X : Type u} (K : Codes X)

def neg (a : X) : X := K.imp a K.bot
def and (a b : X) : X := K.neg (K.imp a (K.neg b))
def or (a b : X) : X := K.imp (K.neg a) b
def ex (x a : X) : X := K.neg (K.all x (K.neg a))
def iff (a b : X) : X := K.and (K.imp a b) (K.imp b a)

def head1 (d h : X) : X := K.imp (K.ex d (K.all d h)) h
def head2 (d a h : X) : X := K.imp (K.all d (K.all a h)) (K.all a (K.all d h))
def head3 (h d a : X) : X := K.imp (K.mem h d) (K.imp (K.eq h a) (K.mem a d))
def head4 (h d a : X) : X := K.imp (K.eq h d) (K.imp (K.mem a h) (K.mem a d))
def head5 (d h : X) : X := K.ex d (K.eq h d)
def head6 (d a h : X) : X := K.imp (K.all d a) (K.imp (K.all d (K.imp a h)) (K.all d h))
def rho8 (a b c u : X) : X := K.imp (K.imp (K.imp c u) a) (K.imp (K.imp a c) (K.imp b c))

def eqVac (a b c : X) : X := K.imp (K.eq a b) (K.all c (K.eq a b))
def memVac (a b c : X) : X := K.imp (K.mem a b) (K.all c (K.mem a b))
/-- The body of the pointed Scott-hull gate. -/
def gateBody (a d h : X) : X :=
  K.imp (K.all h (K.imp (K.mem h a) (K.imp (K.all d (K.imp a (K.imp (K.all d (K.imp
    (K.all a (K.imp (K.mem a d) (K.mem a h))) (K.all h (K.imp a (K.imp (K.all h (K.imp a
    (K.imp (K.mem h a) K.bot))) K.bot))))) K.bot))) K.bot))) (K.imp (K.imp a (K.mem h a)) K.bot)
def qGate (a b c : X) : X := K.all c (K.gateBody c b a)
/-- The machine's gate instance; label `c` must differ from `a` and `b`. -/
def bundle (a b c : X) : X := K.neg (K.imp (K.eqVac a b c) (K.imp (K.memVac a b c) (K.qGate a b c)))

end Codes

/-- A calculus with the propositional and quantifier rules. -/
structure Logic (X : Type u) extends Codes X where
  Prov : X → Prop
  mp {a b : X} : Prov a → Prov (imp a b) → Prov b
  gen (x : X) {a : X} : Prov a → Prov (all x a)
  k (a b : X) : Prov (imp a (imp b a))
  s (a b c : X) : Prov (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  peirce (a b : X) : Prov (imp (imp (imp a b) a) a)
  r2 (d a h : X) : Prov (imp (all d (imp a h)) (imp (all d a) (all d h)))
  h1 (d h : X) : Prov (toCodes.head1 d h)
  h2 (d a h : X) : Prov (toCodes.head2 d a h)

namespace Logic
variable {X : Type u} (S : Logic X)

local infixr:60 " ⟹ " => S.imp

theorem identity (a : X) : S.Prov (a ⟹ a) :=
  S.mp (S.k a a) (S.mp (S.k a (a ⟹ a)) (S.s a (a ⟹ a) a))

/-! ## Finite contexts and the deduction theorem -/

/-- Provability from a finite list of hypotheses, without generalization. -/
inductive Ctx (Γ : List X) : X → Prop
  | hyp {a : X} : a ∈ Γ → Ctx Γ a
  | thm {a : X} : S.Prov a → Ctx Γ a
  | mp {a b : X} : Ctx Γ a → Ctx Γ (S.imp a b) → Ctx Γ b

variable {S}

theorem Ctx.cut {Γ Δ : List X} {a : X} (d : S.Ctx Γ a)
    (h : ∀ b, b ∈ Γ → S.Ctx Δ b) : S.Ctx Δ a := by
  induction d with
  | hyp hb => exact h _ hb
  | thm p => exact .thm p
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem Ctx.close {Γ : List X} {a : X} (d : S.Ctx Γ a) (h : ∀ b, b ∈ Γ → S.Prov b) :
    S.Prov a := by
  induction d with
  | hyp hb => exact h _ hb
  | thm p => exact p
  | mp _ _ ih₁ ih₂ => exact S.mp ih₁ ih₂

theorem Ctx.empty {a : X} (d : S.Ctx [] a) : S.Prov a :=
  d.close fun _ h => absurd h (List.not_mem_nil)

theorem Ctx.lift {Γ : List X} {a : X} (d : S.Ctx Γ a) (h : X) : S.Ctx Γ (S.imp h a) :=
  .mp d (.thm (S.k a h))

theorem Ctx.head {Γ : List X} {a : X} : S.Ctx (a :: Γ) a := .hyp List.mem_cons_self

theorem Ctx.up {Γ : List X} {a : X} (p : S.Ctx Γ a) (h : X) : S.Ctx (h :: Γ) a :=
  p.cut fun _ hb => .hyp (List.mem_cons_of_mem h hb)

theorem Ctx.deduction {Γ : List X} {h a : X} (d : S.Ctx (h :: Γ) a) :
    S.Ctx Γ (S.imp h a) := by
  classical
  induction d with
  | @hyp a ha =>
    by_cases e : a = h
    · subst e; exact .thm (S.identity a)
    · exact (Ctx.hyp ((List.mem_cons.mp ha).resolve_left e)).lift h
  | thm p => exact (Ctx.thm p).lift h
  | @mp b a _ _ ih₁ ih₂ => exact .mp ih₁ (.mp ih₂ (.thm (S.s h b a)))

variable (S)

theorem explosion (a : X) : S.Prov (S.bot ⟹ a) := by
  have h : S.Ctx [S.bot] (S.imp (S.ex S.bot (S.all S.bot a)) a) := .thm (S.h1 S.bot a)
  have hb : S.Ctx [S.bot] S.bot := .hyp (by simp)
  have hk : S.Ctx [S.bot] (S.ex S.bot (S.all S.bot a)) :=
    .mp hb (.thm (S.k S.bot (S.all S.bot (S.neg (S.all S.bot a)))))
  exact (Ctx.mp hk h).deduction.empty

variable {S}

theorem Ctx.explosion {Γ : List X} (a : X) (d : S.Ctx Γ S.bot) : S.Ctx Γ a :=
  .mp d (.thm (S.explosion a))

variable (S)

theorem dne (a : X) : S.Prov (S.neg (S.neg a) ⟹ a) := by
  have p : S.Ctx [S.neg a, S.neg (S.neg a)] (S.neg a) := .hyp (by simp)
  have q : S.Ctx [S.neg a, S.neg (S.neg a)] (S.neg (S.neg a)) := .hyp (by simp)
  have c : S.Ctx [S.neg (S.neg a)] (S.imp (S.neg a) a) :=
    ((Ctx.mp p q).explosion a).deduction
  exact (Ctx.mp c (.thm (S.peirce a S.bot))).deduction.empty

theorem exchange (a b c : X) : S.Prov ((a ⟹ b ⟹ c) ⟹ b ⟹ a ⟹ c) := by
  have pa : S.Ctx [a, b, a ⟹ b ⟹ c] a := .hyp (by simp)
  have pb : S.Ctx [a, b, a ⟹ b ⟹ c] b := .hyp (by simp)
  have pf : S.Ctx [a, b, a ⟹ b ⟹ c] (a ⟹ b ⟹ c) := .hyp (by simp)
  exact (Ctx.mp pb (.mp pa pf)).deduction.deduction.deduction.empty

theorem contraposition (a b : X) : S.Prov ((a ⟹ b) ⟹ S.neg b ⟹ S.neg a) := by
  have pa : S.Ctx [a, S.neg b, S.imp a b] a := .hyp (by simp)
  have pab : S.Ctx [a, S.neg b, S.imp a b] (S.imp a b) := .hyp (by simp)
  have pnb : S.Ctx [a, S.neg b, S.imp a b] (S.neg b) := .hyp (by simp)
  exact (Ctx.mp (.mp pa pab) pnb).deduction.deduction.deduction.empty

variable {S}

theorem Ctx.dne {Γ : List X} {a : X} (p : S.Ctx Γ (S.neg (S.neg a))) : S.Ctx Γ a :=
  .mp p (.thm (S.dne a))

theorem Ctx.byContra {Γ : List X} {a : X} (p : S.Ctx (S.neg a :: Γ) S.bot) : S.Ctx Γ a :=
  p.deduction.dne

theorem Ctx.andIntro {Γ : List X} {a b : X} (p : S.Ctx Γ a) (q : S.Ctx Γ b) :
    S.Ctx Γ (S.and a b) :=
  (Ctx.mp (q.up (S.imp a (S.neg b))) (.mp (p.up (S.imp a (S.neg b))) Ctx.head)).deduction

theorem Ctx.andLeft {Γ : List X} {a b : X} (p : S.Ctx Γ (S.and a b)) : S.Ctx Γ a := by
  have ha : S.Ctx (a :: S.neg a :: Γ) a := .hyp (by simp)
  have hn : S.Ctx (a :: S.neg a :: Γ) (S.neg a) := .hyp (by simp)
  have arrow : S.Ctx (S.neg a :: Γ) (S.imp a (S.neg b)) :=
    ((Ctx.mp ha hn).explosion (S.neg b)).deduction
  exact (Ctx.mp arrow (p.up (S.neg a))).deduction.dne

theorem Ctx.andRight {Γ : List X} {a b : X} (p : S.Ctx Γ (S.and a b)) : S.Ctx Γ b := by
  have hn : S.Ctx (S.neg b :: Γ) (S.neg b) := .hyp (by simp)
  exact (Ctx.mp (hn.lift a) (p.up (S.neg b))).deduction.dne

theorem Ctx.byCases {Γ : List X} (a : X) {c : X}
    (p : S.Ctx (a :: Γ) c) (q : S.Ctx (S.neg a :: Γ) c) : S.Ctx Γ c := by
  have hn : S.Ctx (S.neg c :: Γ) (S.neg c) := .hyp (by simp)
  have hp : S.Ctx (S.neg c :: Γ) (S.imp a c) := p.deduction.up (S.neg c)
  have hna : S.Ctx (S.neg c :: Γ) (S.neg a) := .mp hn (.mp hp (.thm (S.contraposition a c)))
  have hc : S.Ctx (S.neg c :: Γ) c := .mp hna (q.deduction.up (S.neg c))
  exact (Ctx.mp hc hn).deduction.dne

theorem Ctx.orInl {Γ : List X} {a : X} (b : X) (p : S.Ctx Γ a) : S.Ctx Γ (S.or a b) := by
  have h : S.Ctx (S.neg a :: Γ) S.bot := .mp (p.up _) Ctx.head
  exact (h.explosion b).deduction

theorem Ctx.orInr {Γ : List X} (a : X) {b : X} (p : S.Ctx Γ b) : S.Ctx Γ (S.or a b) :=
  p.lift (S.neg a)

theorem Ctx.orElim {Γ : List X} {a b c : X} (p : S.Ctx Γ (S.or a b))
    (qa : S.Ctx (a :: Γ) c) (qb : S.Ctx (b :: Γ) c) : S.Ctx Γ c :=
  Ctx.byCases a qa (qb.cut fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .mp (.hyp (by simp)) (p.up _)
    · exact .hyp (List.mem_cons_of_mem _ hx))

theorem Ctx.iffIntro {Γ : List X} {a b : X} (p : S.Ctx (a :: Γ) b) (q : S.Ctx (b :: Γ) a) :
    S.Ctx Γ (S.iff a b) := Ctx.andIntro p.deduction q.deduction

theorem Ctx.iffMp {Γ : List X} {a b : X} (p : S.Ctx Γ (S.iff a b)) (q : S.Ctx Γ a) :
    S.Ctx Γ b := .mp q p.andLeft

theorem Ctx.iffMpr {Γ : List X} {a b : X} (p : S.Ctx Γ (S.iff a b)) (q : S.Ctx Γ b) :
    S.Ctx Γ a := .mp q p.andRight

/-! ## Quantifiers -/

variable (S)

theorem liftImp (x : X) {a b : X} (p : S.Prov (a ⟹ b)) : S.Prov (S.all x a ⟹ S.all x b) :=
  S.mp (S.gen x p) (S.r2 x a b)

theorem universalVacuity (x y a : X) (h : S.Prov (a ⟹ S.all x a)) :
    S.Prov (S.all y a ⟹ S.all x (S.all y a)) :=
  Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.all y a] _).mp
    (.thm (S.liftImp y h)) |>.mp (.thm (S.h2 y x a)) |>.deduction)

theorem negationVacuity (x a : X) (hv : S.Prov (a ⟹ S.all x a)) :
    S.Prov (S.neg a ⟹ S.all x (S.neg a)) := by
  have hc := S.mp hv (S.contraposition a (S.all x a))
  have hl := S.mp (S.gen x hc) (S.r2 x (S.neg (S.all x a)) (S.neg a))
  have hr := S.mp (S.h1 x a) (S.contraposition (S.ex x (S.all x a)) a)
  have hf : S.Prov (S.neg a ⟹ S.all x (S.neg (S.all x a))) :=
    Ctx.empty (((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm hr)).dne.deduction)
  exact Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm hf)
    |>.mp (.thm hl) |>.deduction)

theorem implicationVacuity (x a b : X)
    (ha : S.Prov (a ⟹ S.all x a)) (hb : S.Prov (b ⟹ S.all x b)) :
    S.Prov ((a ⟹ b) ⟹ S.all x (a ⟹ b)) := by
  have hbLift : S.Prov (b ⟹ S.all x (a ⟹ b)) :=
    Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [b] _).mp (.thm hb)
      |>.mp (.thm (S.liftImp x (S.k b a))) |>.deduction)
  have hnot : S.Prov (S.neg a ⟹ a ⟹ b) := by
    have hp : S.Ctx [a, S.neg a] a := .hyp (by simp)
    have hn : S.Ctx [a, S.neg a] (S.neg a) := .hyp (by simp)
    exact ((Ctx.mp hp hn).explosion b).deduction.deduction.empty
  have haLift : S.Prov (S.neg a ⟹ S.all x (a ⟹ b)) :=
    Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm (S.negationVacuity x a ha))
      |>.mp (.thm (S.liftImp x hnot)) |>.deduction)
  have pc : S.Ctx [a, S.imp a b] (S.all x (a ⟹ b)) :=
    .mp (.mp (a := a) Ctx.head (.hyp (by simp))) (.thm hbLift)
  have pnc : S.Ctx [S.neg a, S.imp a b] (S.all x (a ⟹ b)) := .mp (.hyp (by simp)) (.thm haLift)
  exact (Ctx.byCases a pc pnc).deduction.empty

theorem andVacuity (x a b : X)
    (ha : S.Prov (a ⟹ S.all x a)) (hb : S.Prov (b ⟹ S.all x b)) :
    S.Prov (S.and a b ⟹ S.all x (S.and a b)) :=
  S.negationVacuity x _ (S.implicationVacuity x a _ ha (S.negationVacuity x b hb))

theorem orVacuity (x a b : X)
    (ha : S.Prov (a ⟹ S.all x a)) (hb : S.Prov (b ⟹ S.all x b)) :
    S.Prov (S.or a b ⟹ S.all x (S.or a b)) :=
  S.implicationVacuity x _ b (S.negationVacuity x a ha) hb

theorem iffVacuity (x a b : X)
    (ha : S.Prov (a ⟹ S.all x a)) (hb : S.Prov (b ⟹ S.all x b)) :
    S.Prov (S.iff a b ⟹ S.all x (S.iff a b)) :=
  S.andVacuity x _ _ (S.implicationVacuity x a b ha hb) (S.implicationVacuity x b a hb ha)

theorem botVacuity (x : X) : S.Prov (S.bot ⟹ S.all x S.bot) := S.explosion _

variable {S}

theorem Ctx.forallMp {Γ : List X} (x : X) {a b : X}
    (p : S.Ctx Γ (S.all x a)) (q : S.Ctx Γ (S.all x (S.imp a b))) : S.Ctx Γ (S.all x b) :=
  .mp p (.mp q (.thm (S.r2 x a b)))

/-- Generalization under hypotheses that are vacuous in `x`. -/
theorem Ctx.generalize {Γ : List X} {a : X} (p : S.Ctx Γ a) (x : X)
    (vac : ∀ h, h ∈ Γ → S.Prov (S.imp h (S.all x h))) : S.Ctx Γ (S.all x a) := by
  induction p with
  | hyp h => exact .mp (.hyp h) (.thm (vac _ h))
  | thm d => exact .thm (S.gen x d)
  | mp _ _ ih₁ ih₂ => exact ih₁.forallMp x ih₂

theorem Ctx.existsElim {Γ : List X} (x : X) {a b : X}
    (hv : S.Prov (S.imp b (S.all x b)))
    (p : S.Ctx Γ (S.all x (S.imp a b))) (q : S.Ctx Γ (S.ex x a)) : S.Ctx Γ b := by
  have hnb : S.Ctx (S.neg b :: Γ) (S.all x (S.neg b)) :=
    .mp (.hyp (by simp)) (.thm (S.negationVacuity x b hv))
  have hc : S.Ctx (S.neg b :: Γ) (S.all x (S.imp (S.neg b) (S.neg a))) :=
    (p.up (S.neg b)).forallMp x (.thm (S.gen x (S.contraposition a b)))
  have ha : S.Ctx (S.neg b :: Γ) (S.all x (S.neg a)) := hnb.forallMp x hc
  exact (Ctx.mp ha (q.up (S.neg b))).deduction.dne

variable (S)

theorem existsMono (x : X) {a b : X} (p : S.Prov (a ⟹ b)) :
    S.Prov (S.ex x a ⟹ S.ex x b) :=
  S.mp (S.liftImp x (S.mp p (S.contraposition a b)))
    (S.contraposition (S.all x (S.neg b)) (S.all x (S.neg a)))

/-- `∀` respects a hypothesis-guarded equivalence. -/
theorem allIff (x : X) {a b : X} (p : S.Prov (S.iff a b)) :
    S.Prov (S.iff (S.all x a) (S.all x b)) :=
  Ctx.empty (Ctx.andIntro (.thm (S.liftImp x (Ctx.thm p).andLeft.empty))
    (.thm (S.liftImp x (Ctx.thm p).andRight.empty)))

theorem existsIff (x : X) {a b : X} (p : S.Prov (S.iff a b)) :
    S.Prov (S.iff (S.ex x a) (S.ex x b)) :=
  Ctx.empty (Ctx.andIntro (.thm (S.existsMono x (Ctx.thm p).andLeft.empty))
    (.thm (S.existsMono x (Ctx.thm p).andRight.empty)))

/-! ## Equivalence reasoning under hypotheses -/

variable {S}

theorem Ctx.iffRefl {Γ : List X} (a : X) : S.Ctx Γ (S.iff a a) :=
  Ctx.iffIntro Ctx.head Ctx.head

theorem Ctx.iffSymm {Γ : List X} {a b : X} (p : S.Ctx Γ (S.iff a b)) : S.Ctx Γ (S.iff b a) :=
  Ctx.andIntro p.andRight p.andLeft

theorem Ctx.iffTrans {Γ : List X} {a b c : X} (p : S.Ctx Γ (S.iff a b)) (q : S.Ctx Γ (S.iff b c)) :
    S.Ctx Γ (S.iff a c) :=
  Ctx.iffIntro ((q.up a).iffMp ((p.up a).iffMp Ctx.head))
    ((p.up c).iffMpr ((q.up c).iffMpr Ctx.head))

theorem Ctx.impCongr {Γ : List X} {a a' b b' : X} (p : S.Ctx Γ (S.iff a a'))
    (q : S.Ctx Γ (S.iff b b')) : S.Ctx Γ (S.iff (S.imp a b) (S.imp a' b')) := by
  refine Ctx.iffIntro ?_ ?_
  · refine Ctx.deduction ?_
    exact ((q.up _).up _).iffMp (Ctx.mp (((p.up _).up _).iffMpr Ctx.head) (Ctx.head.up _))
  · refine Ctx.deduction ?_
    exact ((q.up _).up _).iffMpr (Ctx.mp (((p.up _).up _).iffMp Ctx.head) (Ctx.head.up _))

theorem Ctx.negCongr {Γ : List X} {a a' : X} (p : S.Ctx Γ (S.iff a a')) :
    S.Ctx Γ (S.iff (S.neg a) (S.neg a')) := Ctx.impCongr p (Ctx.iffRefl _)

theorem Ctx.andCongr {Γ : List X} {a a' b b' : X} (p : S.Ctx Γ (S.iff a a'))
    (q : S.Ctx Γ (S.iff b b')) : S.Ctx Γ (S.iff (S.and a b) (S.and a' b')) :=
  Ctx.negCongr (Ctx.impCongr p (Ctx.negCongr q))

theorem Ctx.iffOfEq {Γ : List X} {a b : X} (h : a = b) : S.Ctx Γ (S.iff a b) :=
  h ▸ Ctx.iffRefl a

/-- `∀` respects an equivalence proved under hypotheses vacuous in `x`. -/
theorem Ctx.allCongr {Γ : List X} (x : X) {a b : X}
    (vac : ∀ h, h ∈ Γ → S.Prov (S.imp h (S.all x h))) (p : S.Ctx Γ (S.iff a b)) :
    S.Ctx Γ (S.iff (S.all x a) (S.all x b)) := by
  have hab := (p.andLeft).generalize x vac
  have hba := (p.andRight).generalize x vac
  exact Ctx.andIntro (.mp hab (.thm (S.r2 x a b))) (.mp hba (.thm (S.r2 x b a)))

theorem Ctx.exCongr {Γ : List X} (x : X) {a b : X}
    (vac : ∀ h, h ∈ Γ → S.Prov (S.imp h (S.all x h))) (p : S.Ctx Γ (S.iff a b)) :
    S.Ctx Γ (S.iff (S.ex x a) (S.ex x b)) :=
  Ctx.negCongr (Ctx.allCongr x vac (Ctx.negCongr p))

/-- `∃` is monotone under hypotheses. -/
theorem Ctx.exMp {Γ : List X} (x : X) {a b : X}
    (p : S.Ctx Γ (S.all x (S.imp a b))) (q : S.Ctx Γ (S.ex x a)) : S.Ctx Γ (S.ex x b) := by
  have hc : S.Ctx (S.all x (S.neg b) :: Γ) (S.all x (S.imp (S.neg b) (S.neg a))) :=
    (p.up _).forallMp x (.thm (S.gen x (S.contraposition a b)))
  exact (Ctx.mp (Ctx.head.forallMp x hc) (q.up _)).deduction

end Logic

/-- A calculus with a defined equality `E`: a witness `∃x E(y, x)`, vacuity of
atoms in labels they do not mention, and symmetry and transitivity of `E`.
`ok` marks the labels allowed as arguments of `E` (those other than the labels
`E` binds). -/
structure EqLogic (X : Type u) extends Logic X where
  E : X → X → X
  ok : X → Prop
  /-- `∃x E(y, x)`. -/
  witness (x y : X) : x ≠ y → ok x → ok y → Prov (imp (all x (imp (E y x) bot)) bot)
  eVac (a b c : X) : c ≠ a → c ≠ b → ok a → ok b → ok c → Prov (imp (E a b) (all c (E a b)))
  memVac (a b c : X) : c ≠ a → c ≠ b → Prov (imp (mem a b) (all c (mem a b)))
  eSymm (a b : X) : ok a → ok b → Prov (imp (E a b) (E b a))
  eTrans (a b d : X) : ok a → ok b → ok d → Prov (imp (E a b) (imp (E b d) (E a d)))

namespace EqLogic
variable {X : Type u} (S : EqLogic X)

open Logic

/-- `E` is congruent in its first argument. -/
theorem eLeftIff {x y w : X} (hx : S.ok x) (hy : S.ok y) (hw : S.ok w) :
    S.Prov (S.imp (S.E x y) (S.iff (S.E x w) (S.E y w))) := by
  have he : S.Ctx [S.E x y] (S.E x y) := Ctx.head
  have hs : S.Ctx [S.E x y] (S.E y x) := .mp he (.thm (S.eSymm x y hx hy))
  exact (Ctx.iffIntro (.mp Ctx.head (.mp (hs.up _) (.thm (S.eTrans y x w hy hx hw))))
    (.mp Ctx.head (.mp (he.up _) (.thm (S.eTrans x y w hx hy hw))))).deduction.empty

/-- `E` is congruent in its second argument. -/
theorem eRightIff {x y w : X} (hx : S.ok x) (hy : S.ok y) (hw : S.ok w) :
    S.Prov (S.imp (S.E x y) (S.iff (S.E w x) (S.E w y))) := by
  have he : S.Ctx [S.E x y] (S.E x y) := Ctx.head
  have hs : S.Ctx [S.E x y] (S.E y x) := .mp he (.thm (S.eSymm x y hx hy))
  refine (Ctx.iffIntro ?_ ?_).deduction.empty
  · exact .mp (he.up _) (.mp Ctx.head (.thm (S.eTrans w x y hw hx hy)))
  · exact .mp (hs.up _) (.mp Ctx.head (.thm (S.eTrans w y x hw hy hx)))

/-- Specialization of `∀x a` at `y`, given the substitution instance
`E(y, x) → (a → a')` and vacuity of `a'` in `x`. -/
theorem specialize {x y : X} (hxy : x ≠ y) (hx : S.ok x) (hy : S.ok y) {a a' : X}
    (sub : S.Prov (S.imp (S.E y x) (S.imp a a')))
    (vac : S.Prov (S.imp a' (S.all x a'))) : S.Prov (S.imp (S.all x a) a') := by
  have hl : S.Ctx [S.all x a] (S.all x (S.imp a (S.imp (S.E y x) a'))) :=
    .thm (S.gen x (S.mp sub (S.exchange _ _ _)))
  have hm : S.Ctx [S.all x a] (S.all x (S.imp (S.E y x) a')) := Ctx.head.forallMp x hl
  exact (Ctx.existsElim x vac hm (.thm (S.witness x y hxy hx hy))).deduction.empty

/-- Existential introduction at `y`, given `E(y, x) → (a' → a)` and vacuity of
`a'` in `x`. -/
theorem exIntro {x y : X} (hxy : x ≠ y) (hx : S.ok x) (hy : S.ok y) {a a' : X}
    (sub : S.Prov (S.imp (S.E y x) (S.imp a' a)))
    (vac : S.Prov (S.imp a' (S.all x a'))) : S.Prov (S.imp a' (S.ex x a)) := by
  have hv : S.Ctx [a'] (S.all x a') := .mp Ctx.head (.thm vac)
  have hl : S.Ctx [a'] (S.all x (S.imp a' (S.imp (S.E y x) a))) :=
    .thm (S.gen x (S.mp sub (S.exchange _ _ _)))
  exact (Ctx.exMp x (hv.forallMp x hl) (.thm (S.witness x y hxy hx hy))).deduction.empty

end EqLogic

end ZF209.CKernel.Generic
end

section
/-! unit: CKernel.Generic (from ProofSources/CKernel/Generic.lean) -/
section
/-! # The machine's calculus over an abstract code algebra

The machine's calculus has five code constructors (implication, membership,
equality, universal quantification and the falsity code), the heads 1–6, the
restricted propositional axiom, the pointed gate, modus ponens and
generalization. `Sys X` packages a provability predicate on a type of codes `X`
closed under these rules; `Sys.toLogic` reads it as the portable calculus of
`CKernel.Logic`. `CKernel.Equality` derives the defined equality.

Two instances are used: the standard codes in `ℕ` and the codes of any model of
arithmetic. -/
namespace ZF209.CKernel.Generic

universe u

/-- A provability predicate closed under the machine's rules. -/
structure Sys (X : Type u) extends Codes X where
  Prov : X → Prop
  le : X → X → Prop
  mp {a b : X} : Prov a → Prov (imp a b) → Prov b
  gen (x : X) {a : X} : Prov a → Prov (all x a)
  h1 (d h : X) : Prov (toCodes.head1 d h)
  h2 (d a h : X) : Prov (toCodes.head2 d a h)
  h3 (h d a : X) : Prov (toCodes.head3 h d a)
  h4 (h d a : X) : Prov (toCodes.head4 h d a)
  h5 (d h : X) : Prov (toCodes.head5 d h)
  h6 (d a h : X) : Prov (toCodes.head6 d a h)
  r8 (a b c u : X) : le u a → Prov (toCodes.rho8 a b c u)
  gate (a b c : X) : c ≠ a → c ≠ b → Prov (toCodes.bundle a b c)
  refl (a : X) : le a a
  boundLeft {u a : X} (b : X) : le u a → le u (imp a b)
  boundRight {u b : X} (a : X) : le u b → le u (imp a b)

namespace Sys
variable {X : Type u} (S : Sys X)

local infixr:60 " ⟹ " => S.imp

/-- The restricted propositional basis, read in `S`. -/
def rules : RestrictedImplication.Rules S.imp S.le (fun a => PLift (S.Prov a)) where
  mp := fun h a => ⟨S.mp a.down h.down⟩
  row := fun a b c u h => ⟨S.r8 a b c u h⟩
  refl := S.refl
  boundLeft := S.boundLeft
  boundRight := S.boundRight

theorem k (a b : X) : S.Prov (a ⟹ b ⟹ a) := (RestrictedImplication.k S.rules a b).down
theorem peirce (a b : X) : S.Prov (((a ⟹ b) ⟹ a) ⟹ a) :=
  (RestrictedImplication.peirce S.rules a b).down
theorem s (a b c : X) : S.Prov ((a ⟹ b ⟹ c) ⟹ (a ⟹ b) ⟹ a ⟹ c) :=
  (RestrictedImplication.s S.rules a b c).down
theorem composition (a b c : X) : S.Prov ((a ⟹ b) ⟹ (b ⟹ c) ⟹ a ⟹ c) :=
  (RestrictedImplication.composition S.rules a b c).down
theorem exchange (a b c : X) : S.Prov ((a ⟹ b ⟹ c) ⟹ b ⟹ a ⟹ c) :=
  (RestrictedImplication.exchange S.rules a b c).down

theorem identity (a : X) : S.Prov (a ⟹ a) :=
  S.mp (S.k a a) (S.mp (S.k a (a ⟹ a)) (S.s a (a ⟹ a) a))

/-- Distribution of `∀` over implication. -/
theorem r2 (d a h : X) : S.Prov (S.all d (a ⟹ h) ⟹ S.all d a ⟹ S.all d h) :=
  S.mp (S.h6 d a h) (S.exchange (S.all d a) (S.all d (a ⟹ h)) (S.all d h))

/-- The portable calculus read in `S`. -/
def toLogic : Logic X where
  toCodes := S.toCodes
  Prov := S.Prov
  mp := S.mp
  gen := S.gen
  k := S.k
  s := S.s
  peirce := S.peirce
  r2 := S.r2
  h1 := S.h1
  h2 := S.h2

open Logic in
theorem eqVacuity (a b c : X) (hca : c ≠ a) (hcb : c ≠ b) :
    S.Prov (S.eqVac a b c) := by
  have g : S.toLogic.Ctx [] (S.bundle a b c) := .thm (S.gate a b c hca hcb)
  have hn : S.toLogic.Ctx [S.neg (S.eqVac a b c)] (S.neg (S.eqVac a b c)) := Ctx.head
  have hi : S.toLogic.Ctx [S.neg (S.eqVac a b c)]
      (S.imp (S.eqVac a b c) (S.imp (S.memVac a b c) (S.qGate a b c))) :=
    (Ctx.mp (Ctx.head) (hn.up _) |>.explosion (S.toLogic.imp (S.memVac a b c) (S.qGate a b c))
      |>.deduction)
  exact (Ctx.mp hi (g.up _)).deduction.dne.empty

open Logic in
theorem memVacuity (a b c : X) (hca : c ≠ a) (hcb : c ≠ b) :
    S.Prov (S.memVac a b c) := by
  have g : S.toLogic.Ctx [] (S.bundle a b c) := .thm (S.gate a b c hca hcb)
  have hn : S.toLogic.Ctx [S.neg (S.memVac a b c)] (S.neg (S.memVac a b c)) := Ctx.head
  have hm : S.toLogic.Ctx [S.memVac a b c, S.neg (S.memVac a b c)] (S.qGate a b c) :=
    (Ctx.mp Ctx.head (hn.up _)).explosion _
  have hi : S.toLogic.Ctx [S.neg (S.memVac a b c)]
      (S.imp (S.eqVac a b c) (S.imp (S.memVac a b c) (S.qGate a b c))) :=
    (hm.deduction).lift _
  exact (Ctx.mp hi (g.up _)).deduction.dne.empty

end Sys

end ZF209.CKernel.Generic
end


