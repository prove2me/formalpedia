-- Prove2me | Definitions.hex_78.hex_a2.Def_Prove2MeLonelinessHyperplane
-- name    : Prove2MeLonelinessHyperplane
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:35.832877+00:00
-- url     : https://prove2.me/theorems/78a2a35d-d98d-56dc-b218-7653f69de8e1
-- title:
--   Uniform shifted loneliness law on a fixed integer hyperplane — definitions
-- statement:
--   An integer normal is primitive when its coordinates have greatest common divisor one. The finite sample consists of all ordered positive distinct speed vectors bounded by N and satisfying the integer relation. The shift phases are periodic in every coordinate, so all real shift vectors represent the torus. The fraction divides the count of vectors with large supremum deficit by the size of the sample.
-- source:
--   Matthias Beck and Samuel Everett, section 4, maximum loneliness subject to a fixed relation, https://arxiv.org/html/2609.06259v2#S4

import Mathlib

namespace Prove2MeLonelinessHyperplane

open scoped BigOperators

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1-Int.fract x)

def PrimitiveNormal {k : ℕ} (m : Fin k → ℤ) : Prop :=
  (∃ i, m i≠0) ∧ ∀ d : ℕ, (∀ i, d ∣ (m i).natAbs) → d=1

def Admissible {k : ℕ} (m : Fin k → ℤ) : Prop :=
  ∃ x : Fin k → ℝ, Function.Injective x ∧
    (∀ i, 0<x i) ∧ ∑ i, (m i : ℝ)*x i = 0

noncomputable def box {k : ℕ} (m : Fin k → ℤ) (N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact ((Finset.univ.pi (fun _ : Fin k => Finset.Icc 1 N)).image
    (fun v i => v i (Finset.mem_univ i))).filter
      (fun v => Function.Injective v ∧ ∑ i, m i*(v i : ℤ)=0)

noncomputable def shifted {k : ℕ} (v : Fin k → ℕ) (s : Fin k → ℝ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range fun i => phaseDistance (s i+(v i : ℝ)*t))) ''
    Set.Icc (0 : ℝ) 1)

noncomputable def upper {k : ℕ} (m : Fin k → ℤ) (s : Fin k → ℝ) : ℝ :=
  1/2-phaseDistance (∑ i, (m i : ℝ)*(1/2-s i)) /
    (∑ i, ((m i).natAbs : ℝ))

noncomputable def failureFraction {k : ℕ} (m : Fin k → ℤ) (N : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact (((box m N).filter (fun v =>
    ε ≤ sSup (Set.range fun s : Fin k → ℝ => upper m s-shifted v s))).card : ℝ) /
      ((box m N).card : ℝ)

end Prove2MeLonelinessHyperplane


