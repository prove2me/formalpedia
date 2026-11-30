-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:19.695541+00:00
-- url     : https://prove2.me/submissions/465af717-0894-46d8-9c9b-9787a0759061

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_16.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (p : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution {S : Type} [CommRing S] {I : ∀ k, Finset (ι k)} {t : MRingOver S ι}
    (ht : t ∈ KH.cellMon S I) : ∃ d, t = monomial d 1 ∧ (monomial d 1 : MRingOver ℤ ι) ∈ KH.cellMon ℤ I := by
  unfold KH.cellMon at ht
  induction ht using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    exact ⟨Finsupp.single ⟨k, i⟩ 1, rfl, Submonoid.subset_closure ⟨k, i, hi, rfl⟩⟩
  | one => exact ⟨0, rfl, one_mem _⟩
  | mul f g _ _ hf hg =>
    obtain ⟨d, rfl, hd⟩ := hf
    obtain ⟨d', rfl, hd'⟩ := hg
    exact ⟨d + d', by rw [monomial_mul, mul_one], by rw [← mul_one (1 : ℤ), ← monomial_mul]; exact mul_mem hd hd'⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
