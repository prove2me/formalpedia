-- Prove2me | solution 1 for GlobalTheory.SatakeInv.isUnitarySatake_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:38.516351+00:00
-- url     : https://prove2.me/submissions/7782c1f0-db5c-446f-a96a-ff3fc670fe5a

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_6e.hex_a7.Thm_GlobalTheory_SatakeInv_glMap_scalGL_std
import Theorems.hex_3f.hex_4a.Thm_GlobalTheory_SatakeInv_glMap_tinv_std
import Theorems.hex_c2.hex_78.Thm_GlobalTheory_SatakeInv_bijOn_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_SatakeInv_esymm_inv_mul_esymm_card
import Theorems.hex_a5.hex_dc.Thm_GlobalTheory_SatakeInv_scalGL_comm
import Theorems.hex_41.hex_04.Thm_GlobalTheory_SatakeInv_tinv_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
namespace GlobalTheory.SatakeInv
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ)
    (β : Multiset ℂ), IsUnitarySatake O K r β → IsUnitarySatake O K r (β.map (·⁻¹)) := by
  intro O K _ _ _ _ _ _ _ r β hβ
  classical
  obtain ⟨hc, V, i1, i2, ρ, v, hρ, hv, hfix, hT⟩ := hβ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : algebraMap O K ϖ ≠ 0 := by simpa using hϖ.ne_zero
  let u : Kˣ := Units.mk0 _ h0
  have hu : (u : K) = algebraMap O K ϖ := rfl
  have hz := glMap_scalGL_std O K r ϖ u hϖ hu
  have hzv : ρ (scalGL u) v = β.esymm r • v := by
    have := hT r le_rfl {scalGL u} (by
      have e1 : Subtype.val '' ({maxMul (std O K r)} : Set (Lat O K r)) =
          {glMap (scalGL u) (std O K r).1} := by
        ext x
        constructor
        · rintro ⟨M, hM, rfl⟩
          have hM' : M = maxMul (std O K r) := hM
          subst hM'
          show IsLocalRing.maximalIdeal O • (std O K r).1 = glMap (scalGL u) (std O K r).1
          exact hz.symm
        · intro hx
          have hx' : x = glMap (scalGL u) (std O K r).1 := hx
          exact ⟨maxMul (std O K r), rfl, by rw [hx', hz]; rfl⟩
      rw [Finset.coe_singleton, subElem_top, e1]
      exact Set.bijOn_singleton.2 rfl)
    simpa using this
  have hr : β.esymm r ≠ 0 := by
    intro h
    have := hρ (scalGL u) v
    rw [hzv, h, zero_smul, norm_zero] at this
    exact hv (norm_eq_zero.1 this.symm)
  have hprod : β.esymm r = β.prod := by
    rw [← hc, Multiset.esymm, Multiset.powersetCard_self]; simp
  have hne : ∀ b ∈ β, b ≠ 0 := fun b hb h => hr (by rw [hprod]; exact Multiset.prod_eq_zero (h ▸ hb))
  refine ⟨by simp [hc], V, i1, i2, ρ.comp tinv, v, fun g x => hρ _ x, hv,
    fun g hg => hfix _ (glMap_tinv_std g hg), ?_⟩
  intro k hk s hs
  have hb := bijOn_dual hk ϖ u hϖ hu s hs
  have hT' := hT (r - k) (Nat.sub_le r k) _ hb
  rw [Finset.sum_image (fun a _ b _ e => tinv_injective (mul_left_cancel e))] at hT'
  have hterm : ∀ g, ρ (scalGL u * tinv g) v = β.esymm r • (ρ.comp tinv) g v := by
    intro g
    rw [scalGL_comm, map_mul, Module.End.mul_apply, hzv, map_smul]; rfl
  simp only [hterm, ← Finset.smul_sum] at hT'
  refine smul_right_injective V hr ?_
  simp only
  rw [hT', smul_smul]
  congr 1
  have hM := esymm_inv_mul_esymm_card β hne (hc ▸ hk)
  rw [hc] at hM
  rw [← hM]
  have : ((r - k : ℕ) : ℝ) * ((r : ℝ) - ((r - k : ℕ) : ℝ)) / 2 = (k : ℝ) * ((r : ℝ) - k) / 2 := by
    rw [Nat.cast_sub hk]; ring
  rw [this]; ring
end GlobalTheory.SatakeInv
