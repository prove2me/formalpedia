-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.bdd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:03:37.60404+00:00
-- url     : https://prove2.me/submissions/928f03a1-8395-400c-95b5-7decb55a6ee4

import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Theorems.hex_88.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_eq
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
import Theorems.hex_be.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_nfac_add
import Theorems.hex_70.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bchar_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
theorem _root_.solution {la la' : Wt X.Ψ r} {P Q : Frame X.Ψ r → ℂ} (hP : X.IsBddSec la P) (hQ : X.IsBddSec la' Q) :
    X.IsBddSec (la + la') (P * Q) := by
  obtain ⟨C1, hC1⟩ := hP.2
  obtain ⟨C2, hC2⟩ := hQ.2
  refine ⟨⟨hP.1.1.mul hQ.1.1, fun x hx b hb => ?_, fun γ hγ x hx => ?_⟩, C1 * C2, fun x hx => ?_⟩
  · simp only [Pi.mul_apply, hP.1.2.1 x hx b hb, hQ.1.2.1 x hx b hb, bchar_add X hb]
    ring
  · simp only [Pi.mul_apply, hP.1.2.2 γ hγ x hx, hQ.1.2.2 γ hγ x hx, X.χ_add la la' γ hγ]
    ring
  · have h1 := hC1 x hx
    have h2 := hC2 x hx
    have hQn := pnorm_nonneg X la' Q x
    have hPn := pnorm_nonneg X la P x
    have heq : X.pnorm (la + la') (P * Q) x = X.pnorm la P x * X.pnorm la' Q x := by
      rw [pnorm_eq, pnorm_eq, pnorm_eq, nfac_add X hx, Pi.mul_apply, norm_mul]
      ring
    rw [heq]
    exact mul_le_mul h1 h2 hQn (hPn.trans h1)
end ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
