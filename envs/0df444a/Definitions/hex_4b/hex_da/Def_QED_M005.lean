-- Prove2me | Definitions.hex_4b.hex_da.Def_QED_M005
-- name    : QED_M005
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T07:09:53.547041+00:00
-- url     : https://prove2.me/theorems/4bdad7c0-4879-486e-8401-d1717ce14732
-- title:
--   QED-M005 statement definitions
-- statement:
--   Definitions for the QED problem QED-M005, ending with the proposition `Claim`.
--
--   Let N_3 be the least n such that there is H=(H_1,...,H_n), each H_i in C[x_1..x_n] homogeneous of degree 3, with JH nilpotent and x+H not an automorphism of C^n. Hubbers (n<=4) gives N_3>=5; de Bondt (arXiv:2610.24889, unrefereed) gives N_3<=18. Determine N_3; in particular decide whether the Jacobian conjecture holds for cubic homogeneous maps in dimension 5. Board target (the Lean Claim): dimension 5, i.e. prove that every such $x+H$ in dimension 5 is an automorphism (so $N_3>5$); the exact value of $N_3$ is a further question.
-- source:
--   QED open problem QED-M005, https://floration.github.io/QED/#QED-M005

import Mathlib
/-! QED-M005: Smallest dimension of a cubic-homogeneous Jacobian counterexample
The Bass–Connell–Wright / Yagzhev reduction says that a counterexample to the Jacobian conjecture yields one of the form
x + H with H cubic homogeneous and JH nilpotent, in more variables. Such counterexamples are now reported in 18 variables
and none exists in ≤ 4 variables. The smallest number of variables N₃ is unknown; the sharpest open question is
whether the Jacobian conjecture already fails for cubic homogeneous maps in dimension 5.
Informal statement: Let N₃ be the least n such that there is H = (H₁,…,Hₙ), each Hᵢ ∈ ℂ[x₁,…,xₙ] homogeneous of degree 3,
with JH nilpotent and x + H not an automorphism of ℂⁿ. Known: 5 ≤ N₃ ≤ 18 (upper bound from an unrefereed 2026 preprint).
Determine N₃; in particular decide whether the Jacobian conjecture holds for cubic homogeneous maps in dimension 5.
Formalization notes: Claim is HJC(5,3): every cubic homogeneous H in 5 variables over ℂ with nilpotent Jacobian matrix
gives a polynomial automorphism x + H (a two-sided polynomial inverse G, composition via `MvPolynomial.bind₁`).
Claim ⇔ N₃ ≥ 6; ¬Claim ⇔ N₃ = 5 (given the known bound N₃ ≥ 5). The zero polynomial counts as homogeneous of degree 3,
which is harmless. The former companion question d₃ was removed from the problem (it is QED-M004).
For homogeneous H, nilpotency of JH is equivalent to det(I + JH) = 1; we use nilpotency.
-/
namespace OpenProblems.QEDM005

/-- The Jacobian matrix `(∂Hᵢ/∂xⱼ)` of a polynomial map in 5 variables. -/
noncomputable def jac (H : Fin 5 → MvPolynomial (Fin 5) ℂ) :
    Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5) ℂ) :=
  fun i j => MvPolynomial.pderiv j (H i)

/-- `F` is a polynomial automorphism of `ℂ⁵`: it has a two-sided polynomial inverse `G`. -/
def IsPolyAutomorphism (F : Fin 5 → MvPolynomial (Fin 5) ℂ) : Prop :=
  ∃ G : Fin 5 → MvPolynomial (Fin 5) ℂ,
    (∀ i : Fin 5, MvPolynomial.bind₁ G (F i) = MvPolynomial.X i) ∧
    (∀ i : Fin 5, MvPolynomial.bind₁ F (G i) = MvPolynomial.X i)

def Claim : Prop :=
  ∀ H : Fin 5 → MvPolynomial (Fin 5) ℂ,
    (∀ i : Fin 5, (H i).IsHomogeneous 3) → IsNilpotent (jac H) →
      IsPolyAutomorphism (fun i => MvPolynomial.X i + H i)

end OpenProblems.QEDM005


