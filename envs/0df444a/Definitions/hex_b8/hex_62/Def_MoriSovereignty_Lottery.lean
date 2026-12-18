-- Prove2me | Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery
-- name    : MoriSovereignty_Lottery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:03.369105+00:00
-- url     : https://prove2.me/theorems/b86216b4-4d93-5cdf-8ac8-7b6355963e8c
-- title:
--   Finite-support lotteries, marginals, mixtures, expected utility and vNM-rationality
-- statement:
--   $\Delta(\Omega)$ is the set of probability distributions with finite support (lotteries) on $\Omega$. Marginals are pushforwards along projections; $aP + (1-a)Q$ is the mixture; the expected utility of $u$ under $P$ is $\int u\,dP := \sum_{\omega \in \operatorname{supp} P} u(\omega) P(\omega)$ (footnote 2). A preference is a relation $\succsim \subseteq \Delta(\Omega) \times \Delta(\Omega)$. An index $u$ represents $\succsim$ if $P \succsim Q \iff \int u\,dP \ge \int u\,dQ$; $\succsim$ is **vNM-rational** if it is represented by a **bounded** utility index. $\mathcal R$ is the set of vNM-rational preferences. Indifference $\sim$ and strict preference $\succ$ are as usual.
--
--   **Formalization Note** A lottery is a Mathlib `PMF` with finite support (`Lottery Ω`); `IsVNMIndex r u` says `u` is bounded and represents `r`.
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, §2, p. 5, footnote 2

import Mathlib

namespace MoriSovereignty

/-- **Lotteries** `Δ(Ω)`: probability distributions with finite support on `Ω`
(arXiv:2606.25904v2, §2, p. 5).

**Formalization Note** A lottery is a Mathlib `PMF` whose support is finite. -/
def Lottery (Ω : Type*) : Type _ := {P : PMF Ω // P.support.Finite}

namespace Lottery

variable {Ω Ω' : Type*}

/-- The pushforward of a lottery along `f`; marginal distributions (`P_i`, `P_{-i}`, `P_{-J}`) are
pushforwards along projections (arXiv:2606.25904v2, §2, p. 5). -/
noncomputable def map (f : Ω → Ω') (P : Lottery Ω) : Lottery Ω' :=
  ⟨P.1.map f, by rw [PMF.support_map]; exact P.2.image f⟩

/-- The degenerate lottery on `ω`. -/
noncomputable def pure (ω : Ω) : Lottery Ω :=
  ⟨PMF.pure ω, by rw [PMF.support_pure]; exact Set.finite_singleton ω⟩

/-- The two-point distribution on `Bool` giving `true` probability `a ∈ [0, 1]`. -/
noncomputable def coin (a : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (ENNReal.ofReal a) (ENNReal.ofReal (1 - a))) (by
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false]
    rw [← ENNReal.ofReal_add a.2.1 (by linarith [a.2.2])]
    simp)

/-- The mixture `a P + (1 − a) Q` for `a ∈ [0, 1]`. -/
noncomputable def mix (a : unitInterval) (P Q : Lottery Ω) : Lottery Ω :=
  ⟨(coin a).bind (fun b => cond b P.1 Q.1), by
    rw [PMF.support_bind]
    refine (P.2.union Q.2).subset (Set.iUnion₂_subset fun b _ => ?_)
    cases b
    · exact Set.subset_union_right
    · exact Set.subset_union_left⟩

/-- **Expected utility** `∫ u dP := Σ_{ω ∈ supp P} u(ω) P(ω)` (arXiv:2606.25904v2, footnote 2,
p. 5). -/
noncomputable def expect (u : Ω → ℝ) (P : Lottery Ω) : ℝ :=
  ∑ ω ∈ P.2.toFinset, (P.1 ω).toReal * u ω

end Lottery

/-- A **preference** `≿ ⊆ Δ(Ω) × Δ(Ω)`; `r P Q` reads `P ≿ Q`. -/
abbrev Pref (Ω : Type*) : Type _ := Lottery Ω → Lottery Ω → Prop

/-- `u` is a **utility index** for `≿`: the expected utility of `u` represents `≿`
(arXiv:2606.25904v2, §2, p. 5). -/
def Represents {Ω : Type*} (r : Pref Ω) (u : Ω → ℝ) : Prop :=
  ∀ P Q : Lottery Ω, r P Q ↔ Lottery.expect u Q ≤ Lottery.expect u P

/-- `u` is a **bounded** utility index of `≿` (the index of vNM-rationality, arXiv:2606.25904v2,
§2, p. 5). -/
def IsVNMIndex {Ω : Type*} (r : Pref Ω) (u : Ω → ℝ) : Prop :=
  (∃ M : ℝ, ∀ ω, |u ω| ≤ M) ∧ Represents r u

/-- `≿` is **vNM-rational**: some bounded utility index `u` has expected utility representing `≿`
(arXiv:2606.25904v2, §2, p. 5). The set `R` of the paper is `{r | VNMRational r}`. -/
def VNMRational {Ω : Type*} (r : Pref Ω) : Prop :=
  ∃ u : Ω → ℝ, IsVNMIndex r u

/-- Indifference `P ∼ Q`. -/
def Indiff {Ω : Type*} (r : Pref Ω) (P Q : Lottery Ω) : Prop :=
  r P Q ∧ r Q P

/-- Strict preference `P ≻ Q`. -/
def StrictPref {Ω : Type*} (r : Pref Ω) (P Q : Lottery Ω) : Prop :=
  r P Q ∧ ¬ r Q P

end MoriSovereignty


