-- Prove2me | solution 1 for PriorAgnosticAgg.normInst_class_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:59:03.913243+00:00
-- url     : https://prove2.me/submissions/d64e3f9d-2326-474d-a7c6-af5036c36946

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_2e.hex_9d.Def_PriorAgnosticAgg_normInst

universe u

namespace PriorAgnosticAgg

/-- Normalization preserves the information-structure class (arXiv:2604.24517v2, proof of Lemma 3.3,
p. 11: "the conditional independence `s₁ ⊥ s₂ | θ` is equivalent to `s₁ ⊥ s₂ | δ` under the bijection
`θ = θ₁ + Δδ`, and the signal space is unchanged"): `π†` is conditionally independent iff `π` is, and
Blackwell-ordered iff `π` is. -/
theorem normInst_class_iff (I : Instance.{u}) :
    ((normInst I).IsCI ↔ I.IsCI) ∧ ((normInst I).IsBlackwellOrdered ↔ I.IsBlackwellOrdered) :=
  ⟨Iff.rfl, Iff.rfl⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (I : Instance.{u}) :
    ((normInst I).IsCI ↔ I.IsCI) ∧ ((normInst I).IsBlackwellOrdered ↔ I.IsBlackwellOrdered) :=
  normInst_class_iff I
