-- Prove2me | Definitions.hex_96.hex_06.Def_YangMillsScaling_Defs
-- name    : YangMillsScaling_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:55:32.465713+00:00
-- url     : https://prove2.me/theorems/9606c202-23a5-56c5-b6d0-2285d47ee601
-- title:
--   Physical mesh rates and a vanishing-rate family
-- statement:
--   Physical mesh rates, the uniform-gap predicate, and the explicit family $\rho_n=\exp(-1/(n+1))$, whose exact unit-mesh rate is $1/(n+1)$.
-- source:
--   Original user-supplied auxiliary development for the Yang–Mills research program, final research archive dated 2026-12-15, SHA-256 0e4a839d1cb8c0a526403a4a9f090e1eac368666e4e8673ff288343ddcb65a72; work/LeanYangMills/Scaling.lean, declaration YangMills.HasUniformPhysicalGap, lines 24–26. This is a scoped auxiliary result, not a statement from Jaffe–Witten and not a claim of the Clay theorem.

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs

namespace YangMills
open Filter Topology







/-- Physical energy corresponding to a one-step contraction ratio at mesh `a`. -/
noncomputable def physicalRate (r a : ℝ) := gapOfContraction r / a

/-- Positive physical rate `Δ` is uniform over the entire lattice family. -/
def HasUniformPhysicalGap (r : ℕ → ℝ) (a : ℕ → ℝ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ n, Δ ≤ physicalRate (r n) (a n)



/-- The cutoff-resolved example `ρ_n = exp (-1/(n+1))`. Each single-step gap
is positive, but its physical energy vanishes at unit mesh. -/
noncomputable def vanishingRatio (n : ℕ) : ℝ := Real.exp (-((n : ℝ) + 1)⁻¹)

lemma vanishingRatio_pos (n : ℕ) : 0 < vanishingRatio n := Real.exp_pos _
lemma vanishingRatio_lt_one (n : ℕ) : vanishingRatio n < 1 := by
  unfold vanishingRatio
  rw [Real.exp_lt_one_iff]
  have h : 0 < (n : ℝ) + 1 := by positivity
  exact neg_lt_zero.mpr (inv_pos.mpr h)




lemma physicalRate_vanishingRatio (n : ℕ) :
    physicalRate (vanishingRatio n) 1 = 1 / ((n : ℝ) + 1) := by
  simp [physicalRate, vanishingRatio, gapOfContraction, Real.log_exp]



end YangMills


