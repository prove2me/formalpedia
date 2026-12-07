-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.crystalline_firstChern_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:45:10.791613+00:00
-- url     : https://prove2.me/submissions/bfecf296-3d84-4eae-a2dd-874067b0211d

import Mathlib
import Definitions.hex_20.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineFirstChernLevelCompat
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_03.hex_62.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CrystallineFirstChernLevelCompat
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_77.hex_a9.Thm_CrystallineSemistableComparison_Pb_coefficientReduction_firstChernClass_tateTwist
import Theorems.hex_ab.hex_83.Thm_CrystallineSemistableComparison_Pb_deRham_firstChern_to_thickening
import Theorems.hex_b9.hex_a0.Thm_CrystallineSemistableComparison_Pb_thickening_firstChern_existsUnique
import Theorems.hex_44.hex_3e.Thm_CrystallineSemistableComparison_Pb_thickening_firstChern_pullback
import Theorems.hex_13.hex_f8.Thm_GlobalTheory_CompanionTheory_ReductionFirstChern_coefficientReduction_firstChernClass_tateTwist
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_b6.hex_0d.Thm_P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {m : ℕ} {L : Lev (per l K) m} (hL : L.Good)
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (M : Model l K) (s : ℕ)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (U : Cov M.q) (hU : ∀ α, U.d α + m ≤ s) (hs : m ≤ s)
    (a : (dat Amp).Ch M) (x : ((dat Amp).H a).N 2) (hx : (dat Amp).c1H a x) (c : HdR M.q 2) (hcK : IsFirstChernDeRham M.q (lineK a.1) c) :
    (chainOf hL M s (qb_le hL M s) (rHof d hc M s)).Rho (fun n => (show (M.HS false 2).lim from x).1 n) (evB M c) := by
  obtain ⟨N, i, -, -, hi⟩ := a.2
  have hcov := sSup_𝒱D a.1 N i hi
  obtain ⟨z, hz, -⟩ := thickening_firstChern_existsUnique L.γ M.p l s a.1 hcov
  refine ⟨fun k φ => ?_, 0, z, fun n => ?_, fun {e} bs => ?_⟩
  · show algebraMap K L.B (k • φ c) = algebraMap K L.B k * algebraMap K L.B (φ c)
    rw [smul_eq_mul, map_mul]
  · rw [pow_zero, one_smul]
    exact coefficientReduction_firstChernClass_tateTwist (d n) M.p s ((PAlg.base l).cris n) L.lam (hc n) a.1 hcov _ z (hx n) hz
  · rw [pow_zero, one_smul]
    have h1 : bMap M s hL (qb_le hL M s) 2 z = muB L.γB M.q 1 s {⊤} 2 c :=
      thickening_firstChern_pullback (nmB M hL) (QA L M s) (TF 1 s) (Or.inl ⟨rfl, 1, s, rfl⟩) (qb_le hL M s) a.1 s z _ hcov hz
        (deRham_firstChern_to_thickening L.γB M.q s (lineK a.1) c hcK)
    refine Eq.trans ?_ h1.symm
    show ∑ t, algebraMap K L.B (bs.coord t c) • muB L.γB M.q 1 s {⊤} 2 (bs t) = muB L.γB M.q 1 s {⊤} 2 c
    conv_rhs => rw [← bs.sum_repr c]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => (LinearMap.map_smulₛₗ _ _ _).symm
end CrystallineSemistableComparison.Pb.Kap
