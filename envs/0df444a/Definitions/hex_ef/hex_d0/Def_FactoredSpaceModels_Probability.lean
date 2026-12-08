-- Prove2me | Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability
-- name    : FactoredSpaceModels_Probability
-- status  : Definition
-- author  : @holgerdell
-- created : 2026-12-08T14:45:06.804225+00:00
-- url     : https://prove2.me/theorems/efd0c6ad-9f63-5f77-b2e2-b3be90389be8
-- title:
--   Factorization and conditional independence
-- statement:
--   Let $P$ be a probability distribution on a finite factored space $\Omega=\prod_{i\in I}\Omega_i$. We say that $P$ **factorizes** over $\Omega$ if
--   $$
--   P(\omega)=\prod_{i\in I}P(\omega_i)
--   $$
--   holds for all $\omega\in\Omega$, where $P(\omega_i)=P(U_i=\omega_i)$ is the marginal.
--
--   Let $P$ be a probability distribution over a sample space $\Omega$, and let $A,B,C\subseteq\Omega$ be events. We say that $A$ and $B$ are **independent given** $C$, denoted $A\perp^P B\mid C$, if
--   $$
--   P(A\cap C)P(B\cap C)=P(A\cap B\cap C)P(C).
--   $$
--   For random variables $X,Y$, we write $X\perp^P Y\mid C$ if $\{X=x\}\perp^P\{Y=y\}\mid C$ holds for all values $x,y$. For random variables $X,Y,Z$, we write $X\perp^P Y\mid Z$ if this holds given $\{Z=z\}$ for every value $z$. On a factored space, $A\perp^\ast B\mid C$ means that $A\perp^P B\mid C$ holds for every distribution $P$ that factorizes over $\Omega$.
-- source:
--   https://arxiv.org/html/2412.02579v2 (Definitions 4.3 and 6.1 and §6.1)

import Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace FactoredSpaceModels

open Classical Finset BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

noncomputable def marginal (P : PMF Ω) (i₀ : I) : PMF (Ω.Factor i₀) :=
  PMF.ofFintype (fun x => ∑ ω : Ω, if ω i₀ = x then P ω else 0)
    (by
      rw [Finset.sum_comm]
      simpa [Finset.sum_ite_eq, tsum_fintype] using P.tsum_coe)

def Factorizes (P : PMF Ω) : Prop :=
  ∀ ω, P ω = ∏ i, marginal P i (ω i)

def CondIndepEvents {Ω : Type*} (p : PMF Ω) (A B C : Set Ω) : Prop :=
  let P := p.toOuterMeasure
  P (A ∩ C) * P (B ∩ C) = P (A ∩ B ∩ C) * P C

/-- Two random variables are independent given an event `C` if, for every `x` and `y`,
their level sets are independent given `C`. -/
def CondIndepGivenEvent {Ω : Type*} {α β : Type*} (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (C : Set Ω) : Prop :=
  ∀ x y, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} C

def CondIndep {Ω : Type*} {α β γ : Type*}
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z}

def UnivIndepEvents (A B C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C

end FactoredSpaceModels


