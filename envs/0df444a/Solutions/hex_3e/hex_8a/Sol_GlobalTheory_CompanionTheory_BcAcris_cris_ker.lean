-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.cris_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:37.194495+00:00
-- url     : https://prove2.me/submissions/19081b21-aa20-41c7-b119-ce739221ea6a

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_CompanionTheory_BcAcris_adic_ker_of
import Theorems.hex_fe.hex_3d.Thm_GlobalTheory_CompanionTheory_BcAcris_cris_zero_surjective
import Theorems.hex_d0.hex_a7.Thm_GlobalTheory_CompanionTheory_BcAcris_cris_zero_injective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
universe w w'
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution (n : ℕ) (a : Acris l) (h : (base l).cris n a = 0) : ∃ b : Acris l, a = (l : Acris l) ^ n * b := by
  have hl : algebraMap (Acris0 l) (Acris l) (l : Acris0 l) = (l : Acris l) := map_natCast _ _
  have hx : (base l).cris n (algebraMap (Acris0 l) (Acris l) (l : Acris0 l)) ^ n = 0 := by
    rw [hl, map_natCast, (base l).pow_l_acr]
  have hk : ∀ y : Acris0 l, (base l).cris n (algebraMap (Acris0 l) (Acris l) y) = 0 → ∃ c, y = c * (l : Acris0 l) ^ n := by
    intro y hy
    rw [AdicCompletion.algebraMap_apply, cris_of] at hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨c', rfl⟩ := cris_zero_surjective c
    exact ⟨c', cris_zero_injective (Eq.symm (by rw [map_mul, map_pow, map_natCast]; exact hc))⟩
  obtain ⟨b, hb⟩ := adic_ker_of (l : Acris0 l) n ((base l).cris n) hx hk a h
  exact ⟨b, by rw [hb, hl]⟩
end GlobalTheory.CompanionTheory.BcAcris
