-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_l_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:51.907565+00:00
-- url     : https://prove2.me/submissions/982d0773-c76a-437e-9438-34d25e2ed781

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_3a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineGradedPiecesDescriptionStatement
import Definitions.hex_d1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisorStatement
import Definitions.hex_d0.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSaturated
import Theorems.hex_9b.hex_ab.Thm_GlobalTheory_CompanionTheory_PerfFil_Fil0_succ_le
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_T_crystalline_filtration_multiplicative
import Theorems.hex_5e.hex_c9.Thm_GlobalTheory_T_crystalline_graded_pieces_description
import Theorems.hex_c4.hex_48.Thm_GlobalTheory_T_perfectoid_xi_nonZeroDivisor
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (r : ℕ) (z : A.Acr0),
    (l : A.Acr0) * z ∈ A.Fil0 r → z ∈ A.Fil0 r := by
  intro l _ A r
  induction r with
  | zero =>
    intro z _
    rw [(GlobalTheory.T.crystalline_filtration_multiplicative A).1]
    exact Submodule.mem_top
  | succ r ih =>
    intro z hz
    have hzr : z ∈ A.Fil0 r := ih z (Fil0_succ_le A r hz)
    obtain ⟨h1, h2, -⟩ := GlobalTheory.T.crystalline_graded_pieces_description A r
    obtain ⟨w, hw⟩ := h1 z hzr
    have hlw : algebraMap A.W A.Acr0 ((l : A.W) * w) * A.dxi0 r ∈ A.Fil0 (r + 1) := by
      have e : algebraMap A.W A.Acr0 ((l : A.W) * w) * A.dxi0 r =
          (l : A.Acr0) * z - (l : A.Acr0) * (z - algebraMap A.W A.Acr0 w * A.dxi0 r) := by
        rw [map_mul, map_natCast]; ring
      rw [e]
      exact sub_mem hz (Ideal.mul_mem_left _ _ hw)
    have hmem : (l : A.W) * w ∈ Ideal.span {A.xi} := (h2 _).1 hlw
    have hth : (l : A.U) * A.th w = 0 := by
      rw [← map_natCast A.th, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    have hth0 : A.th w = 0 :=
      (mem_nonZeroDivisors_iff_left.1 (GlobalTheory.T.perfectoid_xi_nonZeroDivisor A).1) _ hth
    have hwx : w ∈ Ideal.span {A.xi} := Ideal.Quotient.eq_zero_iff_mem.1 hth0
    have := add_mem hw ((h2 w).2 hwx)
    simpa using this
end GlobalTheory.CompanionTheory.PerfFil
