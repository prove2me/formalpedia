-- Prove2me | Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:52.276175+00:00
-- url     : https://prove2.me/theorems/73e2bf20-cad3-5146-b35f-3ddba7086cf2
-- title:
--   Fractional Slice Domains
-- statement:
--   Definitions and structural lemmas for Fractional Slice Domains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
noncomputable def hfun (P : Frame X.Ψ r → ℂ) (ξ : Fin r → E) (x : Frame X.Ψ r) {n : ℕ}
    (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ)) (t : Fin n → ℂ) : ℂ :=
  P (X.flow ξ (fun τ => ∑ j, t j * (ω j τ : ℂ)) x)
def Om (ξ : Fin r → E) (x : Frame X.Ψ r) {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ)) :
    Set (Fin n → ℝ) :=
  {b | (fun τ => ∑ j, b j * ω j τ) ∈ AdmissibleHermitianColumns.admissibleImaginary X ξ x}
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
noncomputable def Bω : ℝ := ∑ τ : X.Ψ, ∑ j, |ω j τ|
end FractionalSliceDomains
end ReciprocityTheory.ChartRestriction.G.FD


