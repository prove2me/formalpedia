-- Prove2me | solution 1 for GlobalTheory.EigenGenerator.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:21:21.154738+00:00
-- url     : https://prove2.me/submissions/2c3e0496-bb8a-41ad-9e6c-8ef3f8ea64ef

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Theorems.hex_14.hex_2c.Thm_P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e
import Theorems.hex_24.hex_ac.Thm_GlobalTheory_InducedType_galK_bijective
import Theorems.hex_8f.hex_dd.Thm_GlobalTheory_InertCompare_rhoH_apply
import Theorems.hex_6e.hex_3a.Thm_UpperTheory_Ram_inertiaK_trivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.InertCompare Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.EigenGenerator
variable (D : D7) {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.EigenGenerator
theorem _root_.solution (lam : Qbar →+* ℂ_[l]) (h2 : l ∉ D.host.small) (hq : l ≠ D.host.q) {τ τ' : D.what₂.Tau} (hne : τ' ≠ τ) :
    ∃ x : 𝓞 D.host.E, 1 ≤ ‖rhoH D lam τ x - rhoH D lam τ' x‖ := by
  by_contra hcon
  push Not at hcon
  set σ : D.host.E ≃ₐ[D.host.K] D.host.E :=
    (GlobalTheory.InducedType.galK D.host (D.eTau τ))⁻¹ * GlobalTheory.InducedType.galK D.host (D.eTau τ') with hσ
  have hρ : ∀ x, rhoH D lam τ (σ x) = rhoH D lam τ' x := by
    intro x
    rw [rhoH_apply, rhoH_apply]
    congr 1
    change D.host.φ₀ (GlobalTheory.InducedType.galK D.host (D.eTau τ) (σ x)) =
      D.host.φ₀ (GlobalTheory.InducedType.galK D.host (D.eTau τ') x)
    rw [← AlgEquiv.mul_apply, hσ, mul_inv_cancel_left]
  have h1 : σ = 1 := by
    refine UpperTheory.Ram.inertiaK_trivial D.host hl.out h2 hq (primeOf (rhoH D lam τ))
      (natCast_mem_primeOf' _) σ fun x => ?_
    rw [mem_primeOf]
    have : ((σ • x - x : 𝓞 D.host.E) : D.host.E) = σ x - x := rfl
    rw [this, map_sub, hρ, norm_sub_rev]
    exact hcon x
  rw [hσ, inv_mul_eq_one] at h1
  exact hne (D.eTau.injective ((GlobalTheory.InducedType.galK_bijective D.host).1 h1)).symm
end GlobalTheory.EigenGenerator
