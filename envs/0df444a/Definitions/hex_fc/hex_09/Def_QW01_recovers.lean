-- Prove2me | Definitions.hex_fc.hex_09.Def_QW01_recovers
-- name    : QW01_recovers
-- status  : Definition
-- author  : @mprotti
-- created : 2026-12-17T22:52:59.274484+00:00
-- url     : https://prove2.me/theorems/fc090835-1afb-580e-a185-2428e4f018de
-- title:
--   Six-site channel and exact recovery
-- statement:
--   Contract the five local matrices over the four internal wires. Prepare a maximally mixed exterior on sites $3,4,5$ and trace outputs $0,1,5$. Define the resulting channel, its adjoint, the two candidate label maps and the recovery predicate. The goal imposes trace preservation on the encoder separately. Recovery demands an informed trace-preserving decoder that works on every logical matrix.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, pp. 1–3, experiment and §§2–6. AI-assisted derivation.

import Definitions.hex_75.hex_47.Def_QW01_Gates

noncomputable section
namespace QW01
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

/-- b indexes the initially mixed sites (3,4,5), d the discarded outputs
(0,1,5), x the input (0,1,2), y the receiver (2,3,4). -/
def block (U : Gates p) (b d : Three p) : Matrix (Three p) (Three p) ℂ :=
  Matrix.of fun y x =>
    ∑ t₁ : Site p, ∑ t₂ : Site p, ∑ t₃ : Site p, ∑ t₄ : Site p,
      U.g12 (d.2.1, y.1) (t₁,t₂) * U.g34 (y.2.1,y.2.2) (t₃,t₄) *
      U.g01 (d.1,t₁) (x.1,x.2.1) * U.g23 (t₂,t₃) (x.2.2,b.1) *
      U.g45 (t₄,d.2.2) (b.2.1,b.2.2)

def transmit (U : Gates p) (ρ : Matrix (Three p) (Three p) ℂ) :
    Matrix (Three p) (Three p) ℂ :=
  ((p : ℂ)^3)⁻¹ • (∑ b : Three p, ∑ d : Three p,
    block U b d * ρ * (block U b d)ᴴ)

def pull (U : Gates p) (X : Matrix (Three p) (Three p) ℂ) :
    Matrix (Three p) (Three p) ℂ :=
  ((p : ℂ)^3)⁻¹ • (∑ b : Three p, ∑ d : Three p,
    (block U b d)ᴴ * X * block U b d)

def tp {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {m : ℕ}
    (K : Fin m → Matrix B A ℂ) : Prop := (∑ j, (K j)ᴴ * K j) = 1

def applyK {A B : Type} [Fintype A] {m : ℕ}
    (K : Fin m → Matrix B A ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  ∑ j, K j * ρ * (K j)ᴴ

abbrev Encoder (p m : ℕ) := Fin m → Matrix (Three p) (Site p) ℂ
abbrev Decoder (p n : ℕ) := Fin n → Matrix (Site p) (Three p) ℂ

def recovers {m : ℕ} (E : Encoder p m) (U : Gates p) : Prop :=
  ∃ (n : ℕ) (R : Decoder p n), tp R ∧
    ∀ ρ : Matrix (Site p) (Site p) ℂ, applyK R (transmit U (applyK E ρ)) = ρ

def senderPlane (i : Fin 3) (v : Word p) : Labels p :=
  let x := v.1
  let z := v.2
  let r : Word p := if i = 0 then v else if i = 1 then (x+z,z)
                    else (-3*x+2*z,4*x-3*z)
  let t : Word p := if i = 2 then (-3*x+2*z,x-z) else v
  (v, (r.1,-3*r.2), (t.1,6*t.1+4*t.2))

def received (i : Fin 3) (v : Word p) : Labels p :=
  let a := unEven i v
  ((4*a.1,a.2), (4*a.1,-3*a.2/4), (a.1,3*a.1/2+a.2))

end QW01
end


