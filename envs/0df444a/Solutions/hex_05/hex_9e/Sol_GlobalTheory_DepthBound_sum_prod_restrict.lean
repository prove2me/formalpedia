-- Prove2me | solution 1 for GlobalTheory.DepthBound.sum_prod_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:38:52.201163+00:00
-- url     : https://prove2.me/submissions/cf7495d7-dfa8-429d-b2f7-01cc93da5eb8

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
namespace GlobalTheory.DepthBound
theorem _root_.solution {k ι : Type} [CommRing k] [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (P : MvPolynomial (ι × Fin n) k) (hP : ∀ mo ∈ P.support, ∀ l b, mo (l, b) ≠ 0 → b ∈ S)
    (mu mu' : Fin n → (ι →₀ ℕ) → k) (h1 : ∀ mo ∈ P.support, ∀ b ∈ S, mu b (colM mo b) = mu' b (colM mo b))
    (h0 : ∀ b, b ∉ S → mu' b 0 = 1) :
    ∑ mo ∈ P.support, P.coeff mo * ∏ b ∈ S, mu b (colM mo b) =
      ∑ mo ∈ P.support, P.coeff mo * ∏ b, mu' b (colM mo b) := by
  refine Finset.sum_congr rfl fun mo hmo => ?_
  rw [Finset.prod_congr rfl (h1 mo hmo), Finset.prod_subset (Finset.subset_univ S)]
  intro b _ hb
  have : colM mo b = 0 := Finsupp.ext fun l => by
    by_contra h
    exact hb (hP mo hmo l b h)
  rw [this, h0 b hb]
end GlobalTheory.DepthBound
