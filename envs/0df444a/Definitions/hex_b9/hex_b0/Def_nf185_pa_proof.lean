-- Prove2me | Definitions.hex_b9.hex_b0.Def_nf185_pa_proof
-- name    : nf185_pa_proof
-- status  : Definition
-- author  : @LG
-- created : 2026-11-21T17:45:22.25371+00:00
-- url     : https://prove2.me/theorems/b9b0334a-b302-4e35-8443-545167444b05
-- title:
--   NF185 PA: Hilbert calculus for first-order arithmetic
-- statement:
--   Capture-avoiding substitution and free-index tracking on de Bruijn-indexed arithmetic formulas, and a Hilbert-style derivability relation `Derivable Ax φ`: propositional axioms, quantifier instantiation/distribution and existential rules (with the usual not-free side conditions), equality reflexivity and Leibniz substitution, modus ponens and generalization.
-- source:
--   https://github.com/wlad-svennik/notes/blob/bfc960b0725ecab9be07518cc35954662f2592e7/nf-bb185/pa/NF185_PA_verification.tar.xz (Foundation/Logic/Entailment.lean)

import Definitions.hex_fa.hex_87.Def_nf185_pa_arith
import Mathlib.Data.List.Basic

/-! Hilbert proof system for first-order logic with equality over the arithmetic
language, derivability from a set of axiom sentences. Standalone, faithful in
content to FFL.Entailment in the source development. -/
namespace NF185PA

def Term.rename (σ : Nat → Nat) : Term → Term
  | .zero => .zero | .one => .one
  | .var i => .var (σ i)
  | .add a b => .add (Term.rename σ a) (Term.rename σ b)
  | .mul a b => .mul (Term.rename σ a) (Term.rename σ b)

def liftIdx (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => σ i + 1

def Formula.rename (σ : Nat → Nat) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (Term.rename σ a) (Term.rename σ b)
  | .lt a b => .lt (Term.rename σ a) (Term.rename σ b)
  | .and a b => .and (Formula.rename σ a) (Formula.rename σ b)
  | .or a b => .or (Formula.rename σ a) (Formula.rename σ b)
  | .imp a b => .imp (Formula.rename σ a) (Formula.rename σ b)
  | .all a => .all (Formula.rename (liftIdx σ) a)
  | .ex a => .ex (Formula.rename (liftIdx σ) a)

def substIdx (t : Term) : Nat → Term
  | 0 => t
  | i + 1 => .var i

def Term.subst0 (t : Term) : Term → Term
  | .zero => .zero | .one => .one
  | .var i => substIdx t i
  | .add a b => .add (Term.subst0 t a) (Term.subst0 t b)
  | .mul a b => .mul (Term.subst0 t a) (Term.subst0 t b)

def Formula.subst0 (t : Term) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (Term.subst0 t a) (Term.subst0 t b)
  | .lt a b => .lt (Term.subst0 t a) (Term.subst0 t b)
  | .and a b => .and (Formula.subst0 t a) (Formula.subst0 t b)
  | .or a b => .or (Formula.subst0 t a) (Formula.subst0 t b)
  | .imp a b => .imp (Formula.subst0 t a) (Formula.subst0 t b)
  | .all a => .all (Formula.subst0 (Term.rename Nat.succ t) a)
  | .ex a => .ex (Formula.subst0 (Term.rename Nat.succ t) a)

def Term.freeAt (k : Nat) : Term → Prop
  | .zero => False | .one => False
  | .var i => i = k
  | .add a b => Term.freeAt k a ∨ Term.freeAt k b
  | .mul a b => Term.freeAt k a ∨ Term.freeAt k b

def Formula.freeAt (k : Nat) : Formula → Prop
  | .bot => False
  | .eq a b => Term.freeAt k a ∨ Term.freeAt k b
  | .lt a b => Term.freeAt k a ∨ Term.freeAt k b
  | .and a b => Formula.freeAt k a ∨ Formula.freeAt k b
  | .or a b => Formula.freeAt k a ∨ Formula.freeAt k b
  | .imp a b => Formula.freeAt k a ∨ Formula.freeAt k b
  | .all a => Formula.freeAt (k + 1) a
  | .ex a => Formula.freeAt (k + 1) a

inductive Derivable (Ax : Formula → Prop) : Formula → Prop
  | axm {φ : Formula} : Ax φ → Derivable Ax φ
  | prop1 {φ ψ : Formula} : Derivable Ax (.imp φ (.imp ψ φ))
  | prop2 {φ ψ χ : Formula} : Derivable Ax (.imp (.imp φ (.imp ψ χ))
      (.imp (.imp φ ψ) (.imp φ χ)))
  | prop3 {φ ψ : Formula} : Derivable Ax (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ))
  | forallInst {φ : Formula} {t : Term} : Derivable Ax (.imp (.all φ) (Formula.subst0 t φ))
  | forallDist {φ ψ : Formula} : ¬ Formula.freeAt 0 φ →
      Derivable Ax (.imp (.all (.imp φ ψ)) (.imp φ (.all ψ)))
  | exIntro {φ : Formula} {t : Term} : Derivable Ax (.imp (Formula.subst0 t φ) (.ex φ))
  | exElim {φ ψ : Formula} : ¬ Formula.freeAt 0 ψ →
      Derivable Ax (.imp (.all (.imp φ ψ)) (.imp (.ex φ) ψ))
  | eqRefl : Derivable Ax (.all (.eq (.var 0) (.var 0)))
  | eqSubst {φ : Formula} {a b : Term} : Derivable Ax (.imp (.eq a b)
      (.imp (Formula.subst0 a φ) (Formula.subst0 b φ)))
  | mp {φ ψ : Formula} : Derivable Ax (.imp φ ψ) → Derivable Ax φ → Derivable Ax ψ
  | gen {φ : Formula} : Derivable Ax φ → Derivable Ax (.all φ)

end NF185PA


