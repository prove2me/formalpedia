-- Prove2me | Definitions.hex_50.hex_c4.Def_EqualPay_BEST
-- name    : EqualPay_BEST
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:07.232191+00:00
-- url     : https://prove2.me/theorems/50c41a9d-6438-5295-82fe-5f77825e35bc
-- title:
--   BEST objectives (Definitions B.1, B.2), the φ-optima over Appendix B contracts and objectives as families over instances
-- statement:
--   An objective $\varphi$ on an instance is **BEST** (Definition B.2) if for all Appendix B contracts $\alpha,\alpha'$ (i.e. $\alpha\in[0,1]^A$, $\sum_i\alpha_i\le1$, p. 33), all $S\subseteq S'\subseteq T$ and all agents $i$: (i) $u_P(\alpha,S)\le\varphi(\alpha,S)\le f(S)$; (ii) $\varphi(\alpha,S)\le f(S_{-i})+\varphi(\alpha|_i,S_i)$; (iii) $\varphi(\alpha,S)\le\varphi(\alpha,S')$; (iv) $\alpha\le\alpha'$ implies $\varphi(\alpha',S)\le\varphi(\alpha,S)$. $OPT^\varphi_{unc}$ and $OPT^\varphi_{eq}$ are the suprema of $\varphi(\alpha,S)$ over Appendix B contracts (resp. equal-pay ones) and $S\in NE(\alpha)$; an output is worth $\sup_{S\in NE(\alpha)}\varphi(\alpha,S)$ if it is an Appendix B contract and $0$ otherwise. An **objective** (Definition B.1) assigns such a function to every instance; it is BEST if it is BEST on every instance satisfying the standing assumptions with subadditive $f$.
--
--   **Formalization Note** Definition B.1 asks $\varphi$ to be computed by a polynomial-time value-oracle algorithm; the existence statements take any real function and the algorithmic statements access $\varphi$ by a value oracle. Requiring (i)–(iv) only on subadditive instances admits every objective that is BEST in the paper's sense, and keeps profit, reward and welfare BEST (decomposability fails for them on non-subadditive $f$).
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Appendix B.1, Definitions B.1 and B.2, p. 33

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

variable {n m : ℕ}

namespace Instance

variable (I : Instance n m)

/-- `φ` is a **BEST objective on the instance `I`** (Definition B.2, p. 33), for contracts restricted to
`Σ_i α_i ≤ 1` as Appendix B assumes (p. 33):
(i) sandwiched, `u_P(α, S) ≤ φ(α, S) ≤ f(S)`;
(ii) decomposable, `φ(α, S) ≤ f(S_{−i}) + φ(α|i, S_i)`;
(iii) weakly increasing in `S`;
(iv) weakly decreasing in `α` (coordinate-wise).

**Formalization Note** Definition B.1 defines an objective by a polynomial-time algorithm with value-oracle access
to `f`; here `φ` is any real function of `(α, S)` (in the algorithmic theorems it is accessed through a value
oracle). Its non-negativity (Definition B.1) follows from (i) for these contracts, as `f ≥ 0`. -/
def IsBESTOn (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) : Prop :=
  (∀ α, IsIRContract α → ∀ S, I.principalUtil α S ≤ φ α S ∧ φ α S ≤ I.f S) ∧
  (∀ α, IsIRContract α → ∀ S i, φ α S ≤ I.f (I.rest S i) + φ (restrictContract α {i}) (I.part S i)) ∧
  (∀ α, IsIRContract α → ∀ S S', S ⊆ S' → φ α S ≤ φ α S') ∧
  (∀ α α', IsIRContract α → IsIRContract α' → α ≤ α' → ∀ S, φ α' S ≤ φ α S)

/-- `OPT^φ_unc`: the best value of `φ` over Appendix B contracts (`Σα ≤ 1`) and their equilibria
(Definition 5.1 with `u_P` replaced by `φ`, p. 33). -/
noncomputable def OPTphiUnc (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ α S, IsIRContract α ∧ I.IsNE α S ∧ v = φ α S}

/-- `OPT^φ_eq`: the best value of `φ` over equal-pay Appendix B contracts and their equilibria. -/
noncomputable def OPTphiEq (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ α S, IsIRContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧ v = φ α S}

/-- The value of an algorithm's output under `φ`: `sup_{S ∈ NE(α)} φ(α, S)` if `α` is an Appendix B contract,
and `0` otherwise. -/
noncomputable def outValuePhi (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) (α : Fin n → ℝ) : ℝ := by
  classical exact if IsIRContract α then sSup {v : ℝ | ∃ S, I.IsNE α S ∧ v = φ α S} else 0

end Instance

/-- An **objective** (Definition B.1, p. 33): a real function of the contract and the action profile, for every
instance. -/
structure Objective where
  /-- `φ_I(α, S)`. -/
  val : ∀ {n m : ℕ}, Instance n m → (Fin n → ℝ) → Finset (Fin m) → ℝ

/-- A **BEST objective** (Definition B.2, p. 33): BEST on every instance of the classes Appendix B studies.

**Formalization Note** The paper asks for (i)–(iv) "for any instance". Profit, reward and welfare satisfy (ii) only
for subadditive `f` (with `α = 0`, (ii) for the reward is subadditivity), and every reward class of Appendix B
(GS, submodular, XOS) is subadditive; so BEST is required on every instance satisfying the standing assumptions
with subadditive `f`. This admits every objective BEST in the paper's sense. -/
def Objective.IsBEST (φ : Objective) : Prop :=
  ∀ (n m : ℕ) (I : Instance n m), I.IsValid → IsSubadditive I.f → I.IsBESTOn (φ.val I)

end EqualPay


