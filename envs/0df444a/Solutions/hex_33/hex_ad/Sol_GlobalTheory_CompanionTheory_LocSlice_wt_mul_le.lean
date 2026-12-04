-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocSlice.wt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:06.1356+00:00
-- url     : https://prove2.me/submissions/5f815e2b-7253-41bd-8f38-f3df105d43e5

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_CompanionTheory_LocSlice_redSize_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LocSlice
theorem _root_.solution {R₁ R₂ : ℝ} (γ : H E a b) (hγ : γ ∈ ratH E a b) (p : H E a b) (h₁ : logSize p.1 ≤ R₁)
    (h₂ : logSize p.2 ≤ R₂) : wt (γ * p) ≤ 1 + R₁ + R₂ := by
  obtain ⟨⟨A, B⟩, rfl⟩ := hγ
  have h3 := redSize_mul_le A p.1
  have h4 := redSize_mul_le B p.2
  have e : wt (((ratGL E a).prodMap (ratGL E b) (A, B)) * p) =
      1 + redSize (ratGL E a A * p.1) + redSize (ratGL E b B * p.2) := rfl
  rw [e]
  linarith
end GlobalTheory.CompanionTheory.LocSlice
