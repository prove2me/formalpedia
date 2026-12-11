-- Prove2me | Definitions.hex_1d.hex_51.Def_ZF192Chunk13_g2u
-- name    : ZF192Chunk13_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:32:23.715003+00:00
-- url     : https://prove2.me/theorems/1d511c65-0b55-5aec-af93-ad9299dd8e24
-- title:
--   ZF192Chunk13_g2u
-- statement:
--   ZF192Chunk13_g2u is chunk 13 of the ZF192 definition chain in the Palomar ZF192 development, importing the published server module Def_ZF192Chunk12_g2u. It carries the 10 Calculus units preserved verbatim from the keeper body modulo ONLY (a) L3 repoint Definitions.Def_ZF192Chunk12 -> Definitions.Def_ZF192Chunk12_g2u, (b) deletion of keeper local infixr/notation decl lines, and (c) parse-driven rewrites (S.imp applications, s-interp to concatenation, Language.set term form) per keeper metadata server_notes. Formalization Note: Definitions-chunk submission; predecessor Def_ZF192Chunk12_g2u SERVER (PUBLISHED run488 1st poll, job 4fdacc84, tid 70d7941b, server sha 4ba65e6f); FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent; English word axiom only in comments, no axiom declaration line, Chunk06-PUBLISHED precedent); keeper metadata publishable STAGED-VALIDATED-PRESTAGE with own EXIT0; gate488 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF192Chunk13_g2u (10s) WALL 10.98s <=120s pinned v4.33.1 shared-cache zf192 sandbox (sandbox file byte-identical to staged chunk, sha asserted), FULL64 recomputed fresh == keeper metadata.

module

public import Definitions.hex_70.hex_d7.Def_ZF192Chunk12_g2u
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Basic

set_option autoImplicit false
@[expose] public section

section
/-! unit: ZF192Support.Calculus.Standard.ImplicationBasis (from ZF192Support/Calculus/Standard/ImplicationBasis.lean) -/
section

/-! Interpret the restricted implication basis in the PA196 source calculus. -/
namespace ZF192Support.CKernel.Dominated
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

def rules : ZF192Support.CKernel.RestrictedImplication.Rules wim (· ≤ ·) Derivation where
  mp := fun {a b} => mp a b
  row := row
  refl := refl
  boundLeft := le_l
  boundRight := le_r

def rho8_all (a b c u : Nat) :
    Derivation (rho8 a b c u) :=
  ZF192Support.CKernel.RestrictedImplication.rho8All rules a b c u

def composition (a b c : Nat) :
    Derivation (wim (wim a b) (wim (wim b c) (wim a c))) :=
  ZF192Support.CKernel.RestrictedImplication.composition rules a b c

def exchange (a b c : Nat) :
    Derivation (wim (wim a (wim b c)) (wim b (wim a c))) :=
  ZF192Support.CKernel.RestrictedImplication.exchange rules a b c

def k (a b : Nat) :
    Derivation (wim a (wim b a)) :=
  ZF192Support.CKernel.RestrictedImplication.k rules a b

def peirce (a b : Nat) :
    Derivation (wim (wim (wim a b) a) a) :=
  ZF192Support.CKernel.RestrictedImplication.peirce rules a b

def s (a b c : Nat) :
    Derivation (wim (wim a (wim b c)) (wim (wim a b) (wim a c))) :=
  ZF192Support.CKernel.RestrictedImplication.s rules a b c

def lift_right (a b : Nat) (hab : Derivation (wim a b)) (x : Nat) :
    Derivation (wim (wim x a) (wim x b)) :=
  ZF192Support.CKernel.RestrictedImplication.liftRight rules hab x

end ZF192Support.CKernel.Dominated
end

section
/-! unit: ZF192Support.Calculus.Generic.Logic (from ZF192Support/Calculus/Generic/Logic.lean) -/
section
/-! # A portable first-order calculus over an abstract code algebra

`Logic X` packages a provability predicate on a type of codes `X` closed under
modus ponens, generalization, the propositional axioms K, S and Peirce, and the
quantifier axioms: distribution, commutation and `∃x∀x a → a`. Every lemma here
is a fixed proof scheme whose parameters range over `X`, so it holds for
nonstandard codes as well. `EqLogic X` adds the equality witness `∃x (y = x)`,
vacuity of atoms in labels they do not mention, and congruence of atoms under
primitive equality. -/
namespace ZF192Support.CKernel.Generic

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

/-- The stack entries pushed by AX, in order from the new top of the stack. -/
def axImplicationHeads (a d h oldD : X) : List X :=
  [K.head6 d a h, K.head5 d h, K.head4 h d a, K.head3 h d a,
   K.head2 d a h, K.head1 d h, K.rho8 d a h oldD]

def axHeads (a d h oldD oldH : X) : List X :=
  K.axImplicationHeads a d h oldD ++ [K.all oldD oldH]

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


theorem identity (a : X) : S.Prov (S.imp a a) :=
  S.mp (S.k a a) (S.mp (S.k a (S.imp a a)) (S.s a (S.imp a a) a))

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

theorem explosion (a : X) : S.Prov (S.imp S.bot a) := by
  have h : S.Ctx [S.bot] (S.imp (S.ex S.bot (S.all S.bot a)) a) := .thm (S.h1 S.bot a)
  have hb : S.Ctx [S.bot] S.bot := .hyp (by simp)
  have hk : S.Ctx [S.bot] (S.ex S.bot (S.all S.bot a)) :=
    .mp hb (.thm (S.k S.bot (S.all S.bot (S.neg (S.all S.bot a)))))
  exact (Ctx.mp hk h).deduction.empty

variable {S}

theorem Ctx.explosion {Γ : List X} (a : X) (d : S.Ctx Γ S.bot) : S.Ctx Γ a :=
  .mp d (.thm (S.explosion a))

variable (S)

theorem dne (a : X) : S.Prov (S.imp (S.neg (S.neg a)) a) := by
  have p : S.Ctx [S.neg a, S.neg (S.neg a)] (S.neg a) := .hyp (by simp)
  have q : S.Ctx [S.neg a, S.neg (S.neg a)] (S.neg (S.neg a)) := .hyp (by simp)
  have c : S.Ctx [S.neg (S.neg a)] (S.imp (S.neg a) a) :=
    ((Ctx.mp p q).explosion a).deduction
  exact (Ctx.mp c (.thm (S.peirce a S.bot))).deduction.empty

theorem exchange (a b c : X) : S.Prov (S.imp (S.imp a (S.imp b c)) (S.imp b (S.imp a c))) := by
  have pa : S.Ctx [a, b, S.imp a (S.imp b c)] a := .hyp (by simp)
  have pb : S.Ctx [a, b, S.imp a (S.imp b c)] b := .hyp (by simp)
  have pf : S.Ctx [a, b, S.imp a (S.imp b c)] (S.imp a (S.imp b c)) := .hyp (by simp)
  exact (Ctx.mp pb (.mp pa pf)).deduction.deduction.deduction.empty

theorem contraposition (a b : X) : S.Prov (S.imp (S.imp a b) (S.imp (S.neg b) (S.neg a))) := by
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

theorem liftImp (x : X) {a b : X} (p : S.Prov (S.imp a b)) : S.Prov (S.imp (S.all x a) (S.all x b)) :=
  S.mp (S.gen x p) (S.r2 x a b)

theorem universalVacuity (x y a : X) (h : S.Prov (S.imp a (S.all x a))) :
    S.Prov (S.imp (S.all y a) (S.all x (S.all y a))) :=
  Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.all y a] _).mp
    (.thm (S.liftImp y h)) |>.mp (.thm (S.h2 y x a)) |>.deduction)

theorem negationVacuity (x a : X) (hv : S.Prov (S.imp a (S.all x a))) :
    S.Prov (S.imp (S.neg a) (S.all x (S.neg a))) := by
  have hc := S.mp hv (S.contraposition a (S.all x a))
  have hl := S.mp (S.gen x hc) (S.r2 x (S.neg (S.all x a)) (S.neg a))
  have hr := S.mp (S.h1 x a) (S.contraposition (S.ex x (S.all x a)) a)
  have hf : S.Prov (S.imp (S.neg a) (S.all x (S.neg (S.all x a)))) :=
    Ctx.empty (((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm hr)).dne.deduction)
  exact Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm hf)
    |>.mp (.thm hl) |>.deduction)

theorem implicationVacuity (x a b : X)
    (ha : S.Prov (S.imp a (S.all x a))) (hb : S.Prov (S.imp b (S.all x b))) :
    S.Prov (S.imp (S.imp a b) (S.all x (S.imp a b))) := by
  have hbLift : S.Prov (S.imp b (S.all x (S.imp a b))) :=
    Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [b] _).mp (.thm hb)
      |>.mp (.thm (S.liftImp x (S.k b a))) |>.deduction)
  have hnot : S.Prov (S.imp (S.neg a) (S.imp a b)) := by
    have hp : S.Ctx [a, S.neg a] a := .hyp (by simp)
    have hn : S.Ctx [a, S.neg a] (S.neg a) := .hyp (by simp)
    exact ((Ctx.mp hp hn).explosion b).deduction.deduction.empty
  have haLift : S.Prov (S.imp (S.neg a) (S.all x (S.imp a b))) :=
    Ctx.empty ((Ctx.hyp (by simp) : S.Ctx [S.neg a] _).mp (.thm (S.negationVacuity x a ha))
      |>.mp (.thm (S.liftImp x hnot)) |>.deduction)
  have pc : S.Ctx [a, S.imp a b] (S.all x (S.imp a b)) :=
    .mp (.mp (a := a) Ctx.head (.hyp (by simp))) (.thm hbLift)
  have pnc : S.Ctx [S.neg a, S.imp a b] (S.all x (S.imp a b)) := .mp (.hyp (by simp)) (.thm haLift)
  exact (Ctx.byCases a pc pnc).deduction.empty

theorem andVacuity (x a b : X)
    (ha : S.Prov (S.imp a (S.all x a))) (hb : S.Prov (S.imp b (S.all x b))) :
    S.Prov (S.imp (S.and a b) (S.all x (S.and a b))) :=
  S.negationVacuity x _ (S.implicationVacuity x a _ ha (S.negationVacuity x b hb))

theorem orVacuity (x a b : X)
    (ha : S.Prov (S.imp a (S.all x a))) (hb : S.Prov (S.imp b (S.all x b))) :
    S.Prov (S.imp (S.or a b) (S.all x (S.or a b))) :=
  S.implicationVacuity x _ b (S.negationVacuity x a ha) hb

theorem iffVacuity (x a b : X)
    (ha : S.Prov (S.imp a (S.all x a))) (hb : S.Prov (S.imp b (S.all x b))) :
    S.Prov (S.imp (S.iff a b) (S.all x (S.iff a b))) :=
  S.andVacuity x _ _ (S.implicationVacuity x a b ha hb) (S.implicationVacuity x b a hb ha)

theorem botVacuity (x : X) : S.Prov (S.imp S.bot (S.all x S.bot)) := S.explosion _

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

theorem existsMono (x : X) {a b : X} (p : S.Prov (S.imp a b)) :
    S.Prov (S.imp (S.ex x a) (S.ex x b)) :=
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

end ZF192Support.CKernel.Generic
end

section
/-! unit: ZF192Support.Calculus.Generic.System (from ZF192Support/Calculus/Generic/System.lean) -/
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
namespace ZF192Support.CKernel.Generic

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


/-- The restricted propositional basis, read in `S`. -/
def rules : RestrictedImplication.Rules S.imp S.le (fun a => PLift (S.Prov a)) where
  mp := fun h a => ⟨S.mp a.down h.down⟩
  row := fun a b c u h => ⟨S.r8 a b c u h⟩
  refl := S.refl
  boundLeft := S.boundLeft
  boundRight := S.boundRight

theorem k (a b : X) : S.Prov (S.imp a (S.imp b a)) := (RestrictedImplication.k S.rules a b).down
theorem peirce (a b : X) : S.Prov (S.imp (S.imp (S.imp a b) a) a) :=
  (RestrictedImplication.peirce S.rules a b).down
theorem s (a b c : X) : S.Prov (S.imp (S.imp a (S.imp b c)) (S.imp (S.imp a b) (S.imp a c))) :=
  (RestrictedImplication.s S.rules a b c).down
theorem composition (a b c : X) : S.Prov (S.imp (S.imp a b) (S.imp (S.imp b c) (S.imp a c))) :=
  (RestrictedImplication.composition S.rules a b c).down
theorem exchange (a b c : X) : S.Prov (S.imp (S.imp a (S.imp b c)) (S.imp b (S.imp a c))) :=
  (RestrictedImplication.exchange S.rules a b c).down

theorem identity (a : X) : S.Prov (S.imp a a) :=
  S.mp (S.k a a) (S.mp (S.k a (S.imp a a)) (S.s a (S.imp a a) a))

/-- Distribution of `∀` over implication. -/
theorem r2 (d a h : X) : S.Prov (S.imp (S.all d (S.imp a h)) (S.imp (S.all d a) (S.all d h))) :=
  S.mp (S.h6 d a h) (S.exchange (S.all d a) (S.all d (S.imp a h)) (S.all d h))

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

end ZF192Support.CKernel.Generic
end

section
/-! unit: ZF192Support.Calculus.Standard.Kernel (from ZF192Support/Calculus/Standard/Kernel.lean) -/
section
/-! # The machine's calculus on standard codes

`natSys` reads the generic calculus on `ℕ` with the machine's own provability
predicate `ExactProvable`. -/
namespace ZF192Support.CKernel
open CCodeSoundness

/-- The code constructors on standard codes. -/
def natCodes : Generic.Codes Nat where
  imp := impCode
  mem := memCode
  eq := eqCode
  all := allCode
  bot := 1

/-- The machine's calculus on standard codes. -/
def natSys : Generic.Sys Nat where
  toCodes := natCodes
  Prov := ExactProvable
  le := (· ≤ ·)
  mp := fun ha hab => provable_mp ha hab
  gen := fun x {_} h => provable_gen x h
  h1 := fun d h => (Derivation.h1 d h).provable
  h2 := fun d a h => (Derivation.h2 d a h).provable
  h3 := fun h d a => (Derivation.h3 h d a).provable
  h4 := fun h d a => (Derivation.h4 h d a).provable
  h5 := fun d h => (Derivation.h5 d h).provable
  h6 := fun d a h => (Derivation.h6 d a h).provable
  r8 := fun a b c u hu => (Derivation.r8 a b c u hu).provable
  gate := fun a b c hca hcb => (Derivation.gate a b c hca hcb).provable
  refl := Nat.le_refl
  boundLeft := fun b h => Dominated.le_l b h
  boundRight := fun a h => Dominated.le_r a h

end ZF192Support.CKernel
end

section
/-! unit: ZF192Support.Calculus.Internal.Codes (from ZF192Support/Calculus/Internal/Codes.lean) -/
section
/-! # The machine's code constructors in models of arithmetic

The machine codes formulas with the Cantor pairing: implication `4⟨a,b⟩`,
membership `4⟨a,b⟩+1`, quantification `4⟨a,x⟩+2` and equality `4⟨a,b⟩+3`.
This file defines the same constructors in every model of `𝗜𝚺₁`, with Σ0
definitions, and shows that in `ℕ` they are the machine's own. -/
namespace ZF192Support.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The machine's code constructors in `V`. -/
noncomputable def imp (a b : V) : V := 4 * cantor a b
noncomputable def mem (a b : V) : V := 4 * cantor a b + 1
noncomputable def all (x a : V) : V := 4 * cantor a x + 2
noncomputable def eqc (a b : V) : V := 4 * cantor a b + 3

end

def impDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((cantorDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 4, Semiterm.bvar 0])]))))
def memDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((cantorDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 4, Semiterm.bvar 0]), Semiterm.numeral 1])]))))
def allDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((cantorDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 4, Semiterm.bvar 0]), Semiterm.numeral 2])]))))
def eqcDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((cantorDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![Semiterm.numeral 4, Semiterm.bvar 0]), Semiterm.numeral 3])]))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma le_four_mul (c : V) : c ≤ 4 * c := le_mul_of_one_le_left (by simp) (by simp)

instance imp_defined : 𝚺ᴬ₀-Function₂ (imp : V → V → V) via impDef := .mk fun v => by
  simp [impDef, imp]; intro h; rw [h]; exact le_four_mul _

instance mem_defined : 𝚺ᴬ₀-Function₂ (mem : V → V → V) via memDef := .mk fun v => by
  simp [memDef, mem]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

instance all_defined : 𝚺ᴬ₀-Function₂ (all : V → V → V) via allDef := .mk fun v => by
  simp [allDef, all]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

instance eqc_defined : 𝚺ᴬ₀-Function₂ (eqc : V → V → V) via eqcDef := .mk fun v => by
  simp [eqcDef, eqc]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

/-- The generic code algebra on `V`; falsity is the code `1`. -/
noncomputable def codes : CKernel.Generic.Codes V where
  imp := imp
  mem := mem
  eq := eqc
  all := all
  bot := 1

end

/-! ## Agreement with the machine's codes in `ℕ` -/

lemma codes_nat : (codes : CKernel.Generic.Codes ℕ) = CKernel.natCodes := by
  have h1 : (imp : ℕ → ℕ → ℕ) = CCodeSoundness.impCode := by
    funext a b; simp [imp, CCodeSoundness.impCode, cantor_nat]
  have h2 : (mem : ℕ → ℕ → ℕ) = CCodeSoundness.memCode := by
    funext a b; simp [mem, CCodeSoundness.memCode, cantor_nat]
  have h3 : (eqc : ℕ → ℕ → ℕ) = CCodeSoundness.eqCode := by
    funext a b; simp [eqc, CCodeSoundness.eqCode, cantor_nat]
  have h4 : (all : ℕ → ℕ → ℕ) = CCodeSoundness.allCode := by
    funext a b; simp [all, CCodeSoundness.allCode, cantor_nat]
  simp only [codes, CKernel.natCodes, h1, h2, h3, h4]

end ZF192Support.Internal
end

section
/-! unit: ZF192Support.Calculus.Internal.Connectives (from ZF192Support/Calculus/Internal/Connectives.lean) -/
section
/-! # Derived connectives on codes in a model of arithmetic -/
namespace ZF192Support.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Derived connectives in `V`, as in `CKernel.Generic.Codes`. -/
noncomputable def cneg (a : V) : V := imp a 1
noncomputable def cand (a b : V) : V := cneg (imp a (cneg b))
noncomputable def cor (a b : V) : V := imp (cneg a) b
noncomputable def cex (x a : V) : V := cneg (all x (cneg a))
noncomputable def ciff (a b : V) : V := cand (imp a b) (imp b a)
noncomputable def ctop : V := cneg 1

lemma cneg_eq (a : V) : cneg a = (codes : CKernel.Generic.Codes V).neg a := rfl
lemma cand_eq (a b : V) : cand a b = (codes : CKernel.Generic.Codes V).and a b := rfl
lemma cor_eq (a b : V) : cor a b = (codes : CKernel.Generic.Codes V).or a b := rfl
lemma cex_eq (x a : V) : cex x a = (codes : CKernel.Generic.Codes V).ex x a := rfl
lemma ciff_eq (a b : V) : ciff a b = (codes : CKernel.Generic.Codes V).iff a b := rfl

end

def negDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))
def andDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> (Semiterm.numeral 1 :> ![]))))))))))
def orDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.numeral 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))))))
def exDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> (Semiterm.numeral 1 :> ![]))))))))))
def iffDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 3 :> ![]))))) ((andDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance cneg_defined : 𝚺ᴬ₁-Function₁ (cneg : V → V) via negDef := .mk fun v => by
  simp [negDef, cneg]

instance cand_defined : 𝚺ᴬ₁-Function₂ (cand : V → V → V) via andDef := .mk fun v => by
  simp [andDef, cand, cneg]

instance cor_defined : 𝚺ᴬ₁-Function₂ (cor : V → V → V) via orDef := .mk fun v => by
  simp [orDef, cor, cneg]

instance cex_defined : 𝚺ᴬ₁-Function₂ (cex : V → V → V) via exDef := .mk fun v => by
  simp [exDef, cex, cneg]

instance ciff_defined : 𝚺ᴬ₁-Function₂ (ciff : V → V → V) via iffDef := .mk fun v => by
  simp [iffDef, ciff, cand, cneg]

end

/-! ## Unary numerals -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance imp_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (imp : V → V → V) :=
  .of_sigmaOne (.of_zero imp_defined.to_definable)
instance all_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (all : V → V → V) :=
  .of_sigmaOne (.of_zero all_defined.to_definable)
instance eqc_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (eqc : V → V → V) :=
  .of_sigmaOne (.of_zero eqc_defined.to_definable)
instance mem_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (mem : V → V → V) :=
  .of_sigmaOne (.of_zero mem_defined.to_definable)
instance cneg_definable (Γ m) : Γᴬ_[m + 1]-Function₁ (cneg : V → V) :=
  .of_sigmaOne cneg_defined.to_definable
instance cand_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cand : V → V → V) :=
  .of_sigmaOne cand_defined.to_definable
instance cex_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cex : V → V → V) :=
  .of_sigmaOne cex_defined.to_definable
instance ciff_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (ciff : V → V → V) :=
  .of_sigmaOne ciff_defined.to_definable
instance cor_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cor : V → V → V) :=
  .of_sigmaOne cor_defined.to_definable

/-- The predicate defined by a Σ1 formula. -/
instance evalb_definable (D : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ₁-Predicate (fun y : V => D.val.Evalb ![y]) := by
  have : 𝚺ᴬ₁-Predicate (fun y : V => D.val.Evalb ![y]) via D := .mk fun v => by
    have : v = ![v 0] := by funext i; match i with | 0 => rfl
    rw [this]; simp
  exact this.to_definable

end

end ZF192Support.Internal
end

section
/-! unit: ZF192Support.Calculus.Internal.Model (from ZF192Support/Calculus/Internal/Model.lean) -/
section
/-! # The machine's calculus in a model of arithmetic

`ProvRules D V` says that the Σ1 formula `D` defines, in `V`, a predicate on codes
closed under the machine's rules. Such a predicate is a `Sys V` whose codes are
`Internal.codes`, so the generic kernel applies to it. When `D` defines the
machine's provability in `ℕ`, every standard theorem of the machine is a
`D`-theorem of `V` (Σ1 upward absoluteness), and code constructors commute with
the embedding of `ℕ`. -/
namespace ZF192Support.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma le_cantor_left (a b : V) : a ≤ cantor a b := by
  have h := two_mul_cantor a b
  have h2 : 2 * a ≤ 2 * cantor a b := by
    rw [h]
    calc 2 * a ≤ 2 * (a + b) := by simp
      _ = (a + b) + (a + b) := two_mul _
      _ ≤ (a + b) * (a + b) + (a + b) := by simp
      _ = (a + b) * (a + b + 1) := by rw [mul_add (a + b) (a + b) 1, mul_one]
      _ ≤ (a + b) * (a + b + 1) + 2 * b := by simp
  exact le_of_mul_le_mul_left h2 (by simp)

lemma le_cantor_right (a b : V) : b ≤ cantor a b := by
  have h := two_mul_cantor a b
  have h2 : 2 * b ≤ 2 * cantor a b := by rw [h]; simp
  exact le_of_mul_le_mul_left h2 (by simp)

lemma left_le_imp (a b : V) : a ≤ imp a b := le_trans (le_cantor_left a b) (le_four_mul _)
lemma right_le_imp (a b : V) : b ≤ imp a b := le_trans (le_cantor_right a b) (le_four_mul _)

end

/-! ## Casting standard codes -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma cast_imp (a b : ℕ) : ((imp a b : ℕ) : V) = imp (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (imp_defined (V := ℕ)) imp_defined ![a, b]

@[simp] lemma cast_mem (a b : ℕ) : ((mem a b : ℕ) : V) = mem (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (mem_defined (V := ℕ)) mem_defined ![a, b]

@[simp] lemma cast_all (a b : ℕ) : ((all a b : ℕ) : V) = all (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (all_defined (V := ℕ)) all_defined ![a, b]

@[simp] lemma cast_eqc (a b : ℕ) : ((eqc a b : ℕ) : V) = eqc (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (eqc_defined (V := ℕ)) eqc_defined ![a, b]

@[simp] lemma cast_cneg (a : ℕ) : ((cneg a : ℕ) : V) = cneg (a : V) := by simp [cneg]
@[simp] lemma cast_cand (a b : ℕ) : ((cand a b : ℕ) : V) = cand (a : V) (b : V) := by simp [cand]
@[simp] lemma cast_cor (a b : ℕ) : ((cor a b : ℕ) : V) = cor (a : V) (b : V) := by simp [cor]
@[simp] lemma cast_cex (a b : ℕ) : ((cex a b : ℕ) : V) = cex (a : V) (b : V) := by simp [cex]
@[simp] lemma cast_ciff (a b : ℕ) : ((ciff a b : ℕ) : V) = ciff (a : V) (b : V) := by simp [ciff]

end

/-! ## Provability predicates closed under the rules -/

/-- `D` defines in `V` a predicate closed under the machine's rules. -/
structure ProvRules (D : 𝚺ᴬ₁.Semisentence 1) (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop where
  mp {a b : V} : D.val.Evalb ![a] → D.val.Evalb ![imp a b] → D.val.Evalb ![b]
  gen (x : V) {a : V} : D.val.Evalb ![a] → D.val.Evalb ![all x a]
  h1 (d h : V) : D.val.Evalb ![(codes : Codes V).head1 d h]
  h2 (d a h : V) : D.val.Evalb ![(codes : Codes V).head2 d a h]
  h3 (h d a : V) : D.val.Evalb ![(codes : Codes V).head3 h d a]
  h4 (h d a : V) : D.val.Evalb ![(codes : Codes V).head4 h d a]
  h5 (d h : V) : D.val.Evalb ![(codes : Codes V).head5 d h]
  h6 (d a h : V) : D.val.Evalb ![(codes : Codes V).head6 d a h]
  r8 (a b c u : V) : u ≤ a → D.val.Evalb ![(codes : Codes V).rho8 a b c u]
  gate (a b c : V) : c ≠ a → c ≠ b → D.val.Evalb ![(codes : Codes V).bundle a b c]

variable {D : 𝚺ᴬ₁.Semisentence 1} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The generic calculus read in `V`. -/
noncomputable def ProvRules.sys (h : ProvRules D V) : Sys V where
  toCodes := codes
  Prov x := D.val.Evalb ![x]
  le := (· ≤ ·)
  mp := h.mp
  gen := h.gen
  h1 := h.h1
  h2 := h.h2
  h3 := h.h3
  h4 := h.h4
  h5 := h.h5
  h6 := h.h6
  r8 := h.r8
  gate := h.gate
  refl := le_refl
  boundLeft := fun b hu => le_trans hu (left_le_imp _ b)
  boundRight := fun a hu => le_trans hu (right_le_imp a _)

/-- A standard code that `D` accepts in `ℕ` is accepted in `V`. -/
lemma prov_of_nat (n : ℕ) (hn : D.val.Evalb ![n]) : D.val.Evalb (M := V) ![(n : V)] := by
  simpa [Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using
    sigmaOne_upward_absolute (V := V) D ![n] hn

end ZF192Support.Internal
end

section
/-! unit: ZF192Support.Calculus.Internal.TraceRules (from ZF192Support/Calculus/Internal/TraceRules.lean) -/
section
/-! # The machine's calculus in arithmetic models

The machine's axiom templates and proof rules have Σ₁ definitions over the
same code constructors used by the compiler. The provability predicate `D`
says that a trace of these rules contains the requested code. -/
namespace ZF192Support.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZFR.ArithmeticRepresentation
open ZF192Support.Internal (imp mem eqc all codes cantor impDef memDef eqcDef allDef negDef exDef
  cneg cex)

/-! ## The rule over the machine's codes -/

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The axiom templates over the machine's codes. -/
def cAxiom (n : M) : Prop := ∃ a d h u : M,
  n = 0 ∨ n = (codes (V := M)).head6 d a h ∨ n = (codes (V := M)).head5 d h ∨ n = (codes (V := M)).head4 h d a ∨
  n = (codes (V := M)).head3 h d a ∨ n = (codes (V := M)).head2 d a h ∨ n = (codes (V := M)).head1 d h ∨
  (u ≤ d ∧ n = (codes (V := M)).rho8 d a h u) ∨ (a ≠ d ∧ a ≠ h ∧ n = (codes (V := M)).bundle h d a)

/-- One trace step: an axiom, modus ponens, or generalization from earlier entries. -/
def cRule (r xs : M) : Prop :=
  cAxiom r ∨ (∃ b, modelMember b xs ∧ modelMember (imp b r) xs) ∨
  (∃ i b, modelMember b xs ∧ r = all i b)

end

/-! ## Σ1 definitions -/

def head1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((exDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> ![]))))))))))
def head2Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 6 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 6 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![]))))))))))))))))
def head3Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((eqcDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 6 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![]))))))))))))))))
def head4Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((eqcDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 6 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![]))))))))))))))))
def head5Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((eqcDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((exDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![])))))))
def head6Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 7 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 5 :> (Semiterm.bvar 4 :> (Semiterm.bvar 0 :> ![])))))))))))))))))))
def gateBodyDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 10 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 9 :> (Semiterm.bvar 10 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 10 :> (Semiterm.bvar 12 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 12 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 15 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 16 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 18 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 17 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 22 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 21 :> (Semiterm.bvar 19 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 21 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def bundleDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((eqcDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 6 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 8 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((gateBodyDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 10 :> (Semiterm.bvar 9 :> (Semiterm.bvar 8 :> ![])))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((allDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 11 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 10 :> (Semiterm.bvar 0 :> (Semiterm.numeral 1 :> ![]))))))))))))))))))))))))))))))))))
def rho8Def : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 3 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 6 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 6 :> (Semiterm.bvar 7 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 5 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![])))))))))))))))))))

def cAxiomDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ (∃¹ (∃¹ (∃¹ (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 4, Semiterm.numeral 0])) ((head6Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![])))))))) ((head5Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))))) ((head4Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![])))))))) ((head3Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![])))))))) ((head2Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![])))))))) ((head1Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 0, Semiterm.bvar 2])) ((rho8Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 2]))) ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 1]))))) ((bundleDef ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![])))))))))))))
def cRuleDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((cAxiomDef ⇜ (Semiterm.bvar 0 :> ![]))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberFormula ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((memberFormula ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))))))))))) ((∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberFormula ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((allDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))))))
/-- Some `cRule`-trace contains `x`. -/
def D : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (((traceFormula cRuleDef) ⇜ (Semiterm.bvar 0 :> ![]))) ((memberFormula ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


lemma head1Def_iff (y d h : M) : head1Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head1 d h := by
  simp [head1Def, CKernel.Generic.Codes.head1, CKernel.Generic.Codes.ex,
    CKernel.Generic.Codes.neg, codes, cex, cneg]
lemma head2Def_iff (y d a h : M) : head2Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head2 d a h := by
  simp [head2Def, CKernel.Generic.Codes.head2, codes]
lemma head3Def_iff (y h d a : M) : head3Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head3 h d a := by
  simp [head3Def, CKernel.Generic.Codes.head3, codes]
lemma head4Def_iff (y h d a : M) : head4Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head4 h d a := by
  simp [head4Def, CKernel.Generic.Codes.head4, codes]
lemma head5Def_iff (y d h : M) : head5Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head5 d h := by
  simp [head5Def, CKernel.Generic.Codes.head5, CKernel.Generic.Codes.ex,
    CKernel.Generic.Codes.neg, codes, cex, cneg]
lemma head6Def_iff (y d a h : M) : head6Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head6 d a h := by
  simp [head6Def, CKernel.Generic.Codes.head6, codes]
lemma gateBodyDef_iff (y a d h : M) :
    gateBodyDef.val.Evalb ![y, a, d, h] ↔ y = (codes (V := M)).gateBody a d h := by
  simp [gateBodyDef, CKernel.Generic.Codes.gateBody, codes]
lemma bundleDef_iff (y a b c : M) : bundleDef.val.Evalb ![y, a, b, c] ↔ y = (codes (V := M)).bundle a b c := by
  simp [bundleDef, gateBodyDef_iff, CKernel.Generic.Codes.bundle, CKernel.Generic.Codes.neg,
    CKernel.Generic.Codes.eqVac, CKernel.Generic.Codes.memVac, CKernel.Generic.Codes.qGate, codes]

lemma rho8Def_iff (y d a h u : M) :
    rho8Def.val.Evalb ![y, d, a, h, u] ↔ y = (codes (V := M)).rho8 d a h u := by
  simp [rho8Def, CKernel.Generic.Codes.rho8, codes]

lemma cAxiomDef_defined : 𝚺ᴬ₁.DefinedPred (cAxiom (M := M)) cAxiomDef := .mk (by
  intro v
  simp [cAxiomDef, cAxiom, head1Def_iff, head2Def_iff, head3Def_iff, head4Def_iff,
    head5Def_iff, head6Def_iff, bundleDef_iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.constant_eq_singleton, rho8Def_iff]
  constructor
  · rintro ⟨x, x₁, x₂, x₃, h⟩
    simp only [or_assoc] at h
    rcases h with h|h|h|h|h|h|h|h|h
    · exact ⟨x, x₁, x₂, x₃, Or.inl h⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inl h)⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩
    · exact ⟨x, x₁, x₂, x₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)))))))⟩
  · intro hcon
    obtain ⟨a, ha⟩ := hcon
    obtain ⟨d, hd⟩ := ha
    obtain ⟨h', hh⟩ := hd
    obtain ⟨u, huu⟩ := hh
    have hu' := huu
    refine Or.elim hu' (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun hu => ?_) (fun hu => Or.elim hu (fun h8 => ?_) (fun hu => ?_))))))))
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((by exact hu)))))))))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu)))))))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu))))))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu)))))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu))))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inl (Or.inr hu)))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inl (Or.inr hu))⟩
    · exact ⟨a, d, h', u, Or.inl (Or.inr h8)⟩
    · exact ⟨a, d, h', u, Or.inr ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩⟩)

lemma cRuleDef_defined : 𝚺ᴬ₁.DefinedRel (cRule (M := M)) cRuleDef := .mk (by
  intro v
  simp [cRuleDef, cRule, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons',
    cAxiomDef_defined.iff, memberFormula_defined.iff]
  exact or_assoc)

lemma cTrace_defined : 𝚺ᴬ₁.DefinedPred (modelTrace (cRule (M := M))) (traceFormula cRuleDef) :=
  traceFormula_defined cRuleDef cRule cRuleDef_defined

end

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma D_iff (x : M) : D.val.Evalb ![x] ↔ ∃ p, modelTrace cRule p ∧ modelMember x p := by
  simp [D, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', cTrace_defined.iff,
    memberFormula_defined.iff]

end

/-- `C` proves `x` (in `ℕ`). -/
def CProv (x : ℕ) : Prop := D.val.Evalb ![x]

end ZF192Support.Halting
end

section
/-! unit: ZF192Support.Calculus.Internal.DeltaOne (from ZF192Support/Calculus/Internal/DeltaOne.lean) -/
section
/-! # The trace check is Δ1

The rule `cRule` has unbounded witnesses, but each is below the entry it explains: the
parameters of an axiom template are below the template (codes dominate their arguments),
the minor premise of modus ponens is a trace entry (entries are below the list), and the
body and label of a generalization are below it. With these bounds the rule, and the trace
condition built from total Σ1 functions, have Σ1 and Π1 definitions that agree in every
model of `𝗜𝚺₁`. -/
namespace ZF192Support.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZFR.ArithmeticRepresentation
open ZF192Support.Internal (imp mem eqc all codes cantor impDef memDef eqcDef allDef negDef exDef
  cneg cex le_cantor_left le_cantor_right le_four_mul)

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Codes dominate their arguments -/

lemma le_imp_l {x a : M} (b : M) (h : x ≤ a) : x ≤ imp a b :=
  le_trans h (ZF192Support.Internal.left_le_imp a b)
lemma le_imp_r {x b : M} (a : M) (h : x ≤ b) : x ≤ imp a b :=
  le_trans h (ZF192Support.Internal.right_le_imp a b)
lemma le_tag (c t : M) : c ≤ 4 * c + t := le_trans (le_four_mul c) (by simp)
lemma le_all_l {y x : M} (a : M) (h : y ≤ x) : y ≤ all x a :=
  le_trans h (le_trans (le_cantor_right a x) (le_tag _ 2))
lemma le_all_r {y a : M} (x : M) (h : y ≤ a) : y ≤ all x a :=
  le_trans h (le_trans (le_cantor_left a x) (le_tag _ 2))
lemma le_mem_l {y a : M} (b : M) (h : y ≤ a) : y ≤ mem a b :=
  le_trans h (le_trans (le_cantor_left a b) (le_tag _ 1))
lemma le_mem_r {y b : M} (a : M) (h : y ≤ b) : y ≤ mem a b :=
  le_trans h (le_trans (le_cantor_right a b) (le_tag _ 1))
lemma le_eqc_l {y a : M} (b : M) (h : y ≤ a) : y ≤ eqc a b :=
  le_trans h (le_trans (le_cantor_left a b) (le_tag _ 3))
lemma le_eqc_r {y b : M} (a : M) (h : y ≤ b) : y ≤ eqc a b :=
  le_trans h (le_trans (le_cantor_right a b) (le_tag _ 3))

local instance memberCode_definable_delta : 𝚺ᴬ₁-Function₂ (modelMemberCode (M := M)) := memberCodeGraph_defined.to_definable

/-- Trace entries are below the trace. -/
lemma member_lt {b : M} : ∀ xs : M, modelMember b xs → b < xs := by
  have h : ∀ xs : M, modelMemberCode b xs = 1 → b < xs := by
    apply ISigma1.sigma1_order_induction
    · aesop (config := { terminal := true })
    · intro n ih hn
      by_cases hz : n = 0
      · subst n; simp [modelMemberCode_zero] at hn
      have hp := pos_iff_ne_zero.mpr hz
      have he : n = modelListCons (modelListHead n) (modelListTail n) :=
        (modelList_reconstruct n hp).symm
      change modelMember b n at hn
      rw [he, modelMember_cons] at hn
      rcases hn with hb | hb
      · rw [← hb]; exact modelListHead_lt n hp
      · exact lt_trans (ih _ (modelListTail_lt n hp) hb) (modelListTail_lt n hp)
  exact h

/-! ## The bounded rule -/


/-- The axiom templates with parameters below the template. -/
lemma cAxiom_iff_bounded (n : M) : cAxiom n ↔ ∃ a ≤ n, ∃ d ≤ n, ∃ h ≤ n, ∃ u ≤ n,
    n = 0 ∨ n = (codes (V := M)).head6 d a h ∨ n = (codes (V := M)).head5 d h ∨
    n = (codes (V := M)).head4 h d a ∨ n = (codes (V := M)).head3 h d a ∨
    n = (codes (V := M)).head2 d a h ∨ n = (codes (V := M)).head1 d h ∨
    (u ≤ d ∧ n = (codes (V := M)).rho8 d a h u) ∨
    (a ≠ d ∧ a ≠ h ∧ n = (codes (V := M)).bundle h d a) := by
  constructor
  · rintro ⟨a, d, h, u, H⟩
    simp only [CKernel.Generic.Codes.head1, CKernel.Generic.Codes.head2,
      CKernel.Generic.Codes.head3, CKernel.Generic.Codes.head4, CKernel.Generic.Codes.head5,
      CKernel.Generic.Codes.head6, CKernel.Generic.Codes.rho8, CKernel.Generic.Codes.bundle,
      CKernel.Generic.Codes.ex, CKernel.Generic.Codes.neg, CKernel.Generic.Codes.eqVac,
      CKernel.Generic.Codes.memVac, CKernel.Generic.Codes.qGate, codes] at H ⊢
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hu, rfl⟩ | ⟨hd, hh, rfl⟩
    · exact ⟨0, le_rfl, 0, le_rfl, 0, le_rfl, 0, le_rfl, Or.inl rfl⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, zero_le, d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    · exact ⟨0, zero_le, d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], u, le_trans hu (by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl]), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩)))))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, hh, rfl⟩))))))))⟩
  · rintro ⟨a, -, d, -, h, -, u, -, H⟩
    exact ⟨a, d, h, u, H⟩

lemma cRule_iff_bounded (r xs : M) : cRule r xs ↔ cAxiom r ∨
    (∃ b < xs, modelMember b xs ∧ modelMember (imp b r) xs) ∨
    (∃ i ≤ r, ∃ b ≤ r, modelMember b xs ∧ r = all i b) := by
  unfold cRule
  constructor
  · rintro (h | ⟨b, hb, hi⟩ | ⟨i, b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, member_lt _ hb, hb, hi⟩)
    · exact Or.inr (Or.inr ⟨i, le_all_l _ le_rfl, b, le_all_r _ le_rfl, hb, rfl⟩)
  · rintro (h | ⟨b, -, hb, hi⟩ | ⟨i, -, b, -, hb, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, hb, hi⟩)
    · exact Or.inr (Or.inr ⟨i, b, hb, h⟩)

end

/-! ## Δ1 definitions -/

def memberΔ : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberCodeGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 1])))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((memberCodeGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 1])))))

def cAxiomΔ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 4, Semiterm.numeral 0])) ((head6Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![])))))))) ((head5Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))))) ((head4Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![])))))))) ((head3Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![])))))))) ((head2Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![])))))))) ((head1Def ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 0, Semiterm.bvar 2])) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 4 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 4 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 5 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 9 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![])))))))))))))))))))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 2]))) ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 1]))))) ((bundleDef ⇜ (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))))))))))))
  (.mkPi (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 4, Semiterm.numeral 0])) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head6Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head5Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head4Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head3Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head2Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> (Semiterm.bvar 2 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((head1Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0]))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 0, Semiterm.bvar 2])) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 4 :> ![]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 5 :> (Semiterm.bvar 4 :> ![]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 7 :> (Semiterm.bvar 5 :> ![]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((impDef ⇜ (Semiterm.bvar 9 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![])))))))))))))))))))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 2]))) ((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 1]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((bundleDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 4 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 5, Semiterm.bvar 0])))))))))))))

def cRuleΔ : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((cAxiomΔ.sigma ⇜ (Semiterm.bvar 0 :> ![]))) ((Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberΔ.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((memberΔ.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))))))))))) ((Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberΔ.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((allDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))))))))
  (.mkPi (@HVee.hVee _ _ _ Vee.instHVee ((@HVee.hVee _ _ _ Vee.instHVee ((cAxiomΔ.pi ⇜ (Semiterm.bvar 0 :> ![]))) ((Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberΔ.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((impDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((memberΔ.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))))))))))) ((Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((memberΔ.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((allDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![])))))))))))

/-- `n` is a `cRule`-trace. -/
def cTraceΔ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge ((tailIterationGraph ⇜ (Semiterm.numeral 0 :> (Semiterm.bvar 0 :> (Semiterm.bvar 0 :> ![]))))) ((Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((tailIterationGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])) ((∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((listHeadGraph ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![])))) ((listTailGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))))) ((cRuleΔ.sigma ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))))))))))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((tailIterationGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 1 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0]))))) ((Semiformula.ballLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((tailIterationGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> ![]))))) ((@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((listHeadGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((listTailGraph ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((cRuleΔ.pi ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))))))))))))))

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance memberΔ_defined : 𝚫ᴬ₁-Relation (modelMember (M := M)) via memberΔ := .mk <| by
  constructor
  · intro v; simp [memberΔ,
      memberCodeGraph_defined.iff]
  · intro v; simp [memberΔ,
      memberCodeGraph_defined.iff, modelMember]

instance cAxiomΔ_defined : 𝚫ᴬ₁-Predicate (cAxiom (M := M)) via cAxiomΔ := .mk <| by
  constructor
  · intro v; simp [cAxiomΔ, head1Def_iff,
      head2Def_iff, head3Def_iff, head4Def_iff, head5Def_iff, head6Def_iff, bundleDef_iff]
  · intro v; simp [cAxiomΔ, head1Def_iff,
      head2Def_iff, head3Def_iff, head4Def_iff, head5Def_iff, head6Def_iff, bundleDef_iff,
      cAxiom_iff_bounded, CKernel.Generic.Codes.rho8, codes]
    constructor
    · intro hcon
      obtain ⟨x, hx, x₁, hx₁, x₂, hx₂, x₃, hx₃, hu⟩ := hcon
      refine ⟨x, hx, x₁, hx₁, x₂, hx₂, x₃, hx₃, ?_⟩
      simp only [or_assoc] at hu ⊢
      refine hu.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)))))))))))))))
    · intro hcon
      obtain ⟨a, ha, d, hd, h', hh, u, huu, hu⟩ := hcon
      refine ⟨a, ha, d, hd, h', hh, u, huu, ?_⟩
      simp only [or_assoc] at hu ⊢
      refine hu.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩)))))))))))))))

instance cRuleΔ_defined : 𝚫ᴬ₁-Relation (cRule (M := M)) via cRuleΔ := .mk <| by
  constructor
  · intro v; simp [cRuleΔ, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v; simp [cRuleΔ, cRule_iff_bounded]
    exact or_assoc

instance cTraceΔ_defined : 𝚫ᴬ₁-Predicate (modelTrace (cRule (M := M))) via cTraceΔ := .mk <| by
  constructor
  · intro v; simp [cTraceΔ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      tailIterationGraph_defined.iff, ruleHead_defined.iff, ruleTail_defined.iff, eq_comm]
  · intro v; simp [cTraceΔ, Bounding.HierarchySymbol.Semiformula.val_sigma, modelTrace,
      tailIterationGraph_defined.iff, ruleHead_defined.iff, ruleTail_defined.iff, eq_comm]

end

end ZF192Support.Halting
end

section
/-! unit: Foundation.FirstOrder.SetTheory.Basic.Misc (from Foundation/FirstOrder/SetTheory/Basic/Misc.lean) -/


section
/-! # Preperations for set theory

- *NOTE*:
  To avoid the duplicate definitions of `Tarski.Structure Language.set` for models,
  we basically use `SetStructure`, and generated `standardStructure` instead of
  `Tarski.Structure Language.set` itself.
  If you wish to use a type with `Tarski.Structure Language.set`, use `QuotNormalize`.
-/

namespace FFL.FirstOrder

universe w

namespace Language

namespace Set

abbrev Func : ℕ → Type := fun _ ↦ Empty

inductive Rel : ℕ → Type
  | eq : Rel 2
  | mem : Rel 2

end Set

/-- Language of set theory -/
@[reducible]
def set : Language where
  Func := Set.Func
  Rel := Set.Rel


namespace Set

instance (k) : DecidableEq (Set.Func k) := inferInstance

instance (k) : DecidableEq (Set.Rel k) := fun a b => by
  rcases a <;> rcases b <;>
  simp only [reduceCtorEq] <;> try {exact instDecidableTrue} <;> try {exact instDecidableFalse}

instance (k) : Encodable (Set.Func k) := inferInstance

instance (k) : Encodable (Set.Rel k) where
  encode := fun x =>
    match x with
    | Rel.eq => 0
    | Rel.mem => 1
  decode := fun e =>
    match k, e with
    | 2, 0 => some Rel.eq
    | 2, 1 => some Rel.mem
    | _, _ => none
  encodek := fun x => by rcases x <;> simp

instance : (set).DecidableEq := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance : (set).Encodable := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance : (set).Eq := ⟨Rel.eq⟩

instance : (set).Mem := ⟨Rel.mem⟩

lemma rel_eq_eq_or_mem {k : ℕ} (R : (set).Rel k) :
    k = 2 ∧ (R ≍ (Eq.eq : (set).Rel 2) ∨ R ≍ (Mem.mem : (set).Rel 2)) :=
  match R with
  | Rel.eq => ⟨rfl, Or.inl <| by rfl⟩
  | Rel.mem => ⟨by rfl, Or.inr <| by rfl⟩

end Set

end Language

abbrev SetTheory := Theory Language.set

abbrev SetTheorySemiterm (ξ : Type*) (n : ℕ) := Semiterm Language.set ξ n

abbrev SetTheoryTerm (ξ : Type*) := Term Language.set ξ

abbrev SetTheorySemiformula (ξ : Type*) (n : ℕ) := Semiformula Language.set ξ n

abbrev SetTheoryFormula (ξ : Type*) := Formula Language.set ξ

abbrev SetTheorySemisentence (n : ℕ) := Semisentence Language.set n

abbrev SetTheorySentence := Sentence Language.set

abbrev SetTheorySemiproposition (n : ℕ) := Semiproposition Language.set n

abbrev SetTheoryProposition := Proposition Language.set

variable {ξ : Type*} {n : ℕ} [ToString ξ]

def Semiterm.toStringSet : SetTheorySemiterm ξ n → String
  | #x => "x_{" ++ toString (n - 1 - (x : ℕ)) ++ "}"
  | &x => "a_{" ++ toString x ++ "}"

instance : Repr (SetTheorySemiterm ξ n) := ⟨fun t _ ↦ t.toStringSet⟩

instance : ToString (SetTheorySemiterm ξ n) := ⟨fun t ↦ t.toStringSet⟩

def Semiformula.toStringSet : ∀ {n}, SetTheorySemiformula ξ n → String
  | _,                               ⊤ => "⊤"
  | _,                               ⊥ => "⊥"
  | _,            .rel Language.Eq.eq v => toString ((v 0).toStringSet) ++ " = " ++ toString ((v 1).toStringSet)
  | _,          .rel Language.Mem.mem v => toString ((v 0).toStringSet) ++ " ∈ " ++ toString ((v 1).toStringSet)
  | _,           .nrel Language.Eq.eq v => toString ((v 0).toStringSet) ++ " ≠ " ++ toString ((v 1).toStringSet)
  | _,         .nrel Language.Mem.mem v => toString ((v 0).toStringSet) ++ " ∉ " ++ toString ((v 1).toStringSet)
  | _,                           φ ⋏ ψ => "[" ++ toString (φ.toStringSet) ++ "] ∧ [" ++ toString (ψ.toStringSet) ++ "]"
  | _,                           φ ⋎ ψ => "[" ++ toString (φ.toStringSet) ++ "] ∨ [" ++ toString (ψ.toStringSet) ++ "]"
  | n, ∀¹ (rel Language.Mem.mem v 🡒 φ) =>
    "(∀ x" ++ toString (toString n) ++ " ∈ " ++ toString ((v 1).toStringSet) ++ ") [" ++ toString (φ.toStringSet) ++ "]"
  | n, ∃¹ (rel Language.Mem.mem v ⋏ φ) =>
    "(∃ x" ++ toString (toString n) ++ " ∈ " ++ toString ((v 1).toStringSet) ++ ") [" ++ toString (φ.toStringSet) ++ "]"
  | n,                            ∀¹ φ => "(∀ x" ++ toString (toString n) ++ ") [" ++ toString (φ.toStringSet) ++ "]"
  | n,                            ∃¹ φ => "(∃ x" ++ toString (toString n) ++ ") [" ++ toString (φ.toStringSet) ++ "]"

instance : Repr (SetTheorySemiformula ξ n) := ⟨fun φ _ ↦ φ.toStringSet⟩

instance : ToString (SetTheorySemiformula ξ n) := ⟨fun φ ↦ φ.toStringSet⟩

abbrev _root_.FFL.SetStructure (V : Type*) := Membership V V

class Tarski.Structure.Set (M : Type w) [SetStructure M] [Tarski.Structure Language.set M] extends
    Tarski.Structure.Eq Language.set M, Tarski.Structure.Mem Language.set M

attribute [instance] Tarski.Structure.Set.mk

namespace SetTheory

/- ### Auxiliary formulas -/

def isSubsetOf : SetTheorySemisentence 2 := (Semiformula.ballMem (Semiterm.bvar 0) (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 2]))




def isEmpty : SetTheorySemisentence 1 := (∀¹ (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 1])))

def isNonempty : SetTheorySemisentence 1 := (∃¹ (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 1]))

def isSucc : SetTheorySemisentence 2 := (∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 1]) 🡘 (@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.bvar 2])) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 2])))))

/- ### Results on semantic entailment -/

private lemma consequence_of_aux (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type w)
           [SetStructure M]
           [Tarski.Structure Language.set M]
           [Tarski.Structure.Set M]
           [Nonempty M]
           [M↓[Language.set] ⊧* T],
           M↓[Language.set] ⊧ φ) :
    T ⊨ φ :=
  Theory.consequence_iff_consequence.{_, w}.mp <| consequence_iff_eq.mpr fun M _ _ _ hT =>
  letI : (Tarski.Structure.Model Language.set M)↓[Language.set] ⊧* T :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
  Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model Language.set M))
section semantics

variable (M : Type*) [SetStructure M]

instance (priority := 100) standardStructure : Tarski.Structure Language.set M where
  func := fun _ f ↦ Empty.elim f
  rel := fun _ r ↦
    match r with
    | Language.Set.Rel.eq => fun v ↦ v 0 = v 1
    | Language.Set.Rel.mem => fun v ↦ v 0 ∈ v 1

instance : Tarski.Structure.Eq Language.set M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

instance : Tarski.Structure.Mem Language.set M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

lemma standardStructure_unique' (s : Tarski.Structure Language.set M)
    (hEq : Tarski.Structure.Eq Language.set M) (hMem : Tarski.Structure.Mem Language.set M) :
    s = standardStructure M := Tarski.Structure.ext
  (funext₃ fun k f ↦ Empty.elim f)
  (funext₃ fun k r _ =>
    match k, r with
    | _, Language.Eq.eq => by simp
    | _, Language.Mem.mem => by simp)

lemma standardStructure_unique (s : Tarski.Structure Language.set M) [hEq : Tarski.Structure.Eq Language.set M]
    [hMem : Tarski.Structure.Mem Language.set M] : s = standardStructure M :=
  standardStructure_unique' M s hEq hMem


/- ### Normalization -/

/-- Normalize model without =-isomorphic. -/
structure QuotNormalize (M : Type*) [Tarski.Structure Language.set M] [Nonempty M]
    [M↓[Language.set] ⊧* (𝗘𝗤 _ : SetTheory)] : Type _ where
  toQuot : Tarski.Structure.Model Language.set (Tarski.Structure.Eq.QuotEq Language.set M)

namespace QuotNormalize

variable {M : Type*} [s : Tarski.Structure Language.set M] [Nonempty M] [M↓[Language.set] ⊧* (𝗘𝗤 _ : SetTheory)]

def equiv : QuotNormalize M ≃ Tarski.Structure.Model Language.set (Tarski.Structure.Eq.QuotEq Language.set M) where
  toFun x := x.toQuot
  invFun x := ⟨x⟩

def equiv' : QuotNormalize M ≃ Tarski.Structure.Eq.QuotEq Language.set M :=
  equiv.trans (Tarski.Structure.Model.equiv Language.set (Tarski.Structure.Eq.QuotEq Language.set M)).symm

instance : Nonempty (QuotNormalize M) :=
  have : Nonempty (Tarski.Structure.Model Language.set (Tarski.Structure.Eq.QuotEq Language.set M)) := inferInstance
  ⟨equiv.symm this.some⟩

instance : SetStructure (QuotNormalize M) where
  mem y x := equiv x ∈ equiv y

lemma mem_def (x y : QuotNormalize M) : x ∈ y ↔ equiv x ∈ equiv y := by rfl

open Tarski.Structure

instance elementary_equiv : QuotNormalize M ≡ₑ[Language.set] M :=
  have h₁ : QuotNormalize M ≡ₑ[Language.set]
      Tarski.Structure.Model Language.set (Tarski.Structure.Eq.QuotEq Language.set M) := by
    apply ElementaryEquiv.of_equiv equiv
    · intro k R v₁ v₂ h
      rcases Language.Set.rel_eq_eq_or_mem R with ⟨rfl, (rfl | rfl)⟩
      · simp only [eq_lang, Fin.isValue]
        rw [←(equiv (M := M)).apply_eq_iff_eq]
        simp only [h]
      · simp [mem_def, h]
    · intro _ f
      exact IsEmpty.elim' inferInstance f
  have h₂ : Tarski.Structure.Model Language.set (Tarski.Structure.Eq.QuotEq Language.set M) ≡ₑ[Language.set] M :=
    Tarski.Structure.ElementaryEquiv.trans
      (Tarski.Structure.Model.elementaryEquiv Language.set (Tarski.Structure.Eq.QuotEq Language.set M)).symm
      (Tarski.Structure.Eq.QuotEq.elementaryEquiv Language.set M)
  h₁.trans h₂

open Cardinal

variable (M)

lemma card_le : #(QuotNormalize M) ≤ #M := calc
  #(QuotNormalize M) = #(Tarski.Structure.Eq.QuotEq Language.set M) := by
    simpa using Cardinal.mk_congr_lift equiv'
  _  ≤ #M := Cardinal.mk_quotient_le

lemma countable_of_countable [c : Countable M] : Countable (QuotNormalize M) :=
  have : #M ≤ ℵ₀ := mk_le_aleph0_iff.mpr c
  mk_le_aleph0_iff.mp <| le_trans (card_le M) this

end QuotNormalize

end semantics

lemma consequence_of_models (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type*) [SetStructure M] [Nonempty M] [M↓[Language.set] ⊧* T], M↓[Language.set] ⊧ φ) :
    T ⊨ φ := consequence_of_aux T φ fun M _ s _ _ ↦ by
  rcases standardStructure_unique M s
  exact H M

lemma complete (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type*) [SetStructure M] [Nonempty M] [M↓[Language.set] ⊧* T], M↓[Language.set] ⊧ φ) :
    T ⊢ φ := Theory.Proof.complete <| consequence_of_models _ _ H

end SetTheory

namespace SetTheory

end SetTheory
end FFL.FirstOrder


