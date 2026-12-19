-- Prove2me | Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
-- name    : MixedPB_Representation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T02:08:40.445313+00:00
-- url     : https://prove2.me/theorems/ba4cf876-311c-5884-bd3e-26da9933b58d
-- title:
--   Fraction of represented voters (Definition 16)
-- statement:
--   Definition 16 (Appendix G.5): the **fraction of represented voters** of an outcome.
--
--   For a PB instance with voters $N=\{1,\dots,n\}$ and an outcome $P^*\subseteq P$, the represented voters are those with non-zero satisfaction, i.e. those approving at least one selected project:
--
--   $$
--   R(P^*)=\{\,i\in N : A_i\cap P^*\neq\emptyset\,\}.
--   $$
--
--   The fraction of represented voters is
--
--   $$
--   \rho(P^*)=\frac{|R(P^*)|}{n}.
--   $$
--
--   This is the coverage measure the paper uses to evaluate mixed rules containing Greedy Chamberlin–Courant, a rule that aims to maximize the number of voters with non-zero satisfaction rather than proportionality.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix G.5 'Further Experimental Results for Other Rules', Definition 16 (fraction of represented voters)

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- The voters with non-zero satisfaction: those approving at least one project of `S`. -/
def representedVoters (I : Instance n P) (S : Finset P) : Finset (Fin n) :=
  Finset.univ.filter fun i => (I.approvals i ∩ S).Nonempty

/-- Definition 16: the fraction of represented voters, `|{i ∈ N | A_i ∩ P* ≠ ∅}| / n`. -/
def representedFraction (I : Instance n P) (S : Finset P) : ℝ :=
  ((representedVoters I S).card : ℝ) / n

end MixedPB


