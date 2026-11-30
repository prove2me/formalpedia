-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.isMultiHomog_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:34.585833+00:00
-- url     : https://prove2.me/submissions/afe61962-b92e-491b-8a6b-13c0b79e649c

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by
  classical
  intro m hm k
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  simp [Finset.sum_add_distrib, hf m₁ h₁ k, hg m₂ h₂ k]
end GlobalTheory.CompanionTheory.Ar.PB
