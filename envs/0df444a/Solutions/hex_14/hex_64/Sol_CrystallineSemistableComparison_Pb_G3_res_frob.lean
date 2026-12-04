-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.res_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:30.862235+00:00
-- url     : https://prove2.me/submissions/c8f83de0-3767-4a95-9812-7a40b71d8677

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_e3.hex_60.Thm_CrystallineSemistableComparison_Pb_G3_residue_field_card_le_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] : ∃ f : ℕ, 0 < f ∧ ∀ z : r.k, z ^ l ^ f = z := by
  let _ := ZMod.algebra r.k l
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hr : Module.rank (ZMod l) r.k ≤ Module.finrank ℚ_[l] K := rank_le fun s hs => residue_field_card_le_finrank r s hs
  haveI : Module.Finite (ZMod l) r.k := Module.rank_lt_aleph0_iff.1 (hr.trans_lt Cardinal.natCast_lt_aleph0)
  haveI : Finite r.k := Module.finite_of_finite (ZMod l)
  letI := Fintype.ofFinite r.k
  obtain ⟨n, -, hn⟩ := FiniteField.card r.k l
  refine ⟨n, n.pos, fun z => ?_⟩
  rw [← hn]
  exact FiniteField.pow_card z
end CrystallineSemistableComparison.Pb.G3
