-- Prove2me | Definitions.hex_3b.hex_1a.Def_DSDensity1246_Main_Supplement_discreteLaw
-- name    : DSDensity1246_Main_Supplement_discreteLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T05:50:39.780777+00:00
-- url     : https://prove2.me/theorems/3b1ad3da-24a1-5a78-99df-8ad55e5cc2d0
-- title:
--   Discrete data laws: all sets measurable and a countable set of probability one
-- statement:
--   A data law on a set $Z$ (a $\sigma$-algebra on $Z$ together with a probability measure on it) is **discrete** when its $\sigma$-algebra consists of all subsets of $Z$ and some countable set $S\subseteq Z$ has probability one. Equivalently, the law is a countable convex combination of point masses and every event is measurable.
--
--   **Formalization Note** The paper speaks of "a distribution $D$ over $\mathcal X\times\mathcal Y$" and fixes no $\sigma$-algebra. The general `DataLaw` of this mission carries an arbitrary $\sigma$-algebra, and errors and failure probabilities are outer probabilities. An upper bound quantified over all such laws is false: two point masses at the same outcome with different $\sigma$-algebras give the same sample almost surely, but a set that meets the atom of the $\sigma$-algebra has outer probability one, so no learner succeeds on both (counterexample of dbenbenn to the first statement of Theorem 3). For a discrete law all outer probabilities are probabilities and are countable sums. The hard laws of the lower bounds (Theorems 5 and 8) are already required to have the $\sigma$-algebra of all sets.
-- source:
--   Chirag Pabbaraju, The Optimal Sample Complexity of Multiclass and List Learning, STOC 2027 submission #1246 (October 2026), §3, p. 12; Theorem 3, p. 19

import Definitions.hex_fe.hex_2d.Def_DSDensity1246_Main_Supplement_probability

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
namespace DSDensity1246.Main.Supplement

/-- A **discrete data law**: the σ-algebra consists of all sets, and some countable set of
outcomes has probability one. Pabbaraju, *The Optimal Sample Complexity of Multiclass and List
Learning*, STOC 2027 submission #1246, §3, p.12: "a data distribution `D` over `X × Y`".

**Formalization Note.** The paper fixes no σ-algebra. A `DataLaw` carries an arbitrary one, and
the errors `hypothesisError`, `listError` and the probability `failureProbability` are outer
probabilities. For an upper bound that must hold for *every* law this is too permissive: two
Dirac laws at the same point with different σ-algebras produce the same sample almost surely,
while a set meeting the atom of the σ-algebra has outer probability one, so no learner succeeds
on both (counterexample of dbenbenn to the first statement of Theorem 3). For a discrete law
every event is measurable and every probability is a countable sum, so the outer probabilities
are probabilities. The hard laws of the lower bounds (Theorems 5 and 8) are already required to
have the σ-algebra of all sets. -/
def IsDiscreteLaw {Z : Type*} (D : DataLaw Z) : Prop :=
  D.1 = ⊤ ∧ ∃ S : Set Z, S.Countable ∧
    (letI : MeasurableSpace Z := D.1
     (D.2 : Measure Z) S = 1)

end DSDensity1246.Main.Supplement


