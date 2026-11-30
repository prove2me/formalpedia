-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_smul_c101152b41e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:17.363106+00:00
-- url     : https://prove2.me/submissions/5de8e77a-9951-4bcd-aef5-4ab9b0d56595

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_26.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_apply_7413009be642

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {a : Ω} (ha : a ∈ locAlg x Q) (m : stalk O x Q B) :
    resMap O x Q B ⟨a • (m : V), smul_mem_stalk hPQ ha m.2⟩ = rs x Q a • resMap O x Q B m := by
  obtain ⟨F, G, hFG, _, rfl⟩ := mem_locAlg_iff.1 ha
  rw [rs_frac hPQ hFG]
  have hrel : resOf O Q F G ⊗ₜ[ℤ] m - (1 : FractionRing (MRingOver (kap O) ι ⧸ Q)) ⊗ₜ[ℤ]
      (⟨(aeval x F / aeval x G) • (m : V), smul_mem_stalk hPQ ha m.2⟩ : stalk O x Q B) ∈ resRel O x Q B :=
    ⟨F, G, hFG, m, _, rfl, rfl⟩
  have h0 := (Submodule.Quotient.mk_eq_zero
    (Submodule.span (FractionRing (MRingOver (kap O) ι ⧸ Q)) (resRel O x Q B))).2 (Submodule.subset_span hrel)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
  rw [resMap_apply, resMap_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact h0.symm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
