-- Prove2me | Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
-- name    : OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
-- status  : Definition
-- author  : @Tariolle
-- created : 2026-12-17T00:54:54.372253+00:00
-- url     : https://prove2.me/theorems/06a2021e-9c92-513a-ad97-59959d5ea3b0
-- title:
--   Brocard reduction: local gains and the prime contribution
-- statement:
--   For a prime $p$, a flag type $s\in\{\text{short},\text{long}\}$ and $k\in\mathbb N$, the **gain** used in the Brocard reduction is
--
--   $$\operatorname{gain}(p,s,k)=\begin{cases}0,&k=0,\\-\tfrac12,&k=1,\\ \rho_s\,\bigl(k-2-3\cdot[p=3]\bigr),&k\ge2,\end{cases}\qquad \rho_{\text{short}}=0.309,\ \rho_{\text{long}}=0.155.$$
--
--   For natural numbers $A,J$ the **contribution** of $p$ is
--
--   $$\operatorname{contribution}(A,J)(p)=\operatorname{gain}\bigl(p,\text{short},v_p(A)\bigr)+\operatorname{gain}\bigl(p,\text{long},v_p(J)\bigr).$$
--
--   These are the per-prime weights that the hexagonal cyclic height inequality sums when it is applied to the primitive sum $(A, J, 1)$ coming from $n!=4AJ$.
--
--   **Formalization Note** The rates are decimal literals in $\mathbb R$. Source of `contribution`: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/HeightBridge.lean#L27-L28.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (Lemma 3). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/LowJets.lean#L62-L70

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Brocard

def rate (s : Bool) : ℝ := if s then 0.309 else 0.155

/-- This avoids any Full condition, including for primes dividing exactly once. -/
def gain (p : Nat.Primes) (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
  rate s * ((k:ℝ) - 2 - if p.val = 3 then 3 else 0)

def contribution (A J : ℕ) (p : Nat.Primes) : ℝ :=
  gain p true (A.factorization p.val) + gain p false (J.factorization p.val)

end OAI.NumberTheory.Beal.Cyclic.Brocard


