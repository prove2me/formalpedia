-- Prove2me | Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments
-- name    : HKOT23_Experiments
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:15:02.915+00:00
-- url     : https://prove2.me/theorems/2d5bfd6a-3e00-4636-84b5-6d94beb1b498
-- title:
--   HKOT23 — Experiments
-- statement:
--   Operational definitions for the HKOT23 Experiments interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics

set_option autoImplicit false
noncomputable section
open QAlgorithms Matrix

namespace HKOT23

abbrev Register (d a : ℕ) := Fin d × Fin a

/-- Finite adaptive experiments, with a separate auxiliary quantum register.
Known operations are unrestricted here, as required for the query lower bound.
The `query` constructor includes inverse and quantum-controlled access. -/
inductive Experiment (d a : ℕ) (Output : Type) where
  | halt (value : Output)
  | evolve (V : Matrix.unitaryGroup (Register d a) ℂ) (next : Experiment d a Output)
  | query (adjoint : Bool) (control : Option (Fin a → Bool)) (next : Experiment d a Output)
  | measure (next : Register d a → Experiment d a Output)
  | random (r : ℕ) (weight : Fin r → ℝ) (nonneg : ∀ j, 0 ≤ weight j)
      (normalized : ∑ j, weight j=1) (next : Fin r → Experiment d a Output)

namespace Experiment

def oracleMatrix {d a : ℕ} (U : Unitary d) (adjoint : Bool)
    (control : Option (Fin a → Bool)) : Matrix (Register d a) (Register d a) ℂ :=
  Matrix.of fun x y => if x.2=y.2 then
    if (control.map (fun f => f x.2)).getD true then
      (if adjoint then (U : Matrix (Fin d) (Fin d) ℂ)ᴴ else U) x.1 y.1
    else if x.1=y.1 then 1 else 0
  else 0

def expectation {d a : ℕ} {Output : Type} (P : Experiment d a Output)
    (U : Unitary d) (ψ : EuclideanSpace ℂ (Register d a)) (f : Output → ℝ) : ℝ :=
  match P with
  | .halt v => ‖ψ‖^2*f v
  | .evolve V next => expectation next U (act V ψ) f
  | .query adj ctrl next => expectation next U (act (oracleMatrix U adj ctrl) ψ) f
  | .measure next => ∑ x, expectation (next x) U ((ψ x) • ket x) f
  | .random _ p _ _ next => ∑ j, p j*expectation (next j) U ψ f

def probability {d a : ℕ} {Output : Type} (P : Experiment d a Output)
    (U : Unitary d) (ψ : EuclideanSpace ℂ (Register d a)) (E : Output → Prop) : ℝ :=
  open Classical in P.expectation U ψ (fun v => if E v then 1 else 0)

def queries {d a : ℕ} {Output : Type} : Experiment d a Output → ℕ
  | .halt _ => 0
  | .evolve _ next => queries next
  | .query _ _ next => 1+queries next
  | .measure next => Finset.univ.sup (fun x => queries (next x))
  | .random _ _ _ _ next => Finset.univ.sup (fun x => queries (next x))

def ForwardUncontrolled {d a : ℕ} {Output : Type} : Experiment d a Output → Prop
  | .halt _ => True
  | .evolve _ next => ForwardUncontrolled next
  | .query adj ctrl next => adj=false ∧ ctrl=none ∧ ForwardUncontrolled next
  | .measure next => ∀ x, ForwardUncontrolled (next x)
  | .random _ _ _ _ next => ∀ x, ForwardUncontrolled (next x)

end Experiment

end HKOT23


