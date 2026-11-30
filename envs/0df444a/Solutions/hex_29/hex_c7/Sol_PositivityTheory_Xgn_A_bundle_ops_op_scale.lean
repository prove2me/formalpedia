-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.op_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:52.139673+00:00
-- url     : https://prove2.me/submissions/5cbd902a-765d-461f-ac43-5a20df2a0d41

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_79.hex_11.Thm_PositivityTheory_Xgn_A_bundle_ops_locFree_comap
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K]
  [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (E : ChartBundle O (mseg x) N V)
    (c : Ω) (hc : c ≠ 0) : ∃ E' : ChartBundle O (mseg x) N V, IsScaled x c E.lat E'.lat := by
  obtain ⟨hE, hE'⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V).2 E
  let e : V ≃ₗ[Ω] V := LinearEquiv.smulOfNeZero Ω V c⁻¹ (inv_ne_zero hc)
  have he : ∀ v, e v = c⁻¹ • v := fun _ => rfl
  let Γ : (∀ k, ι k) → AddSubgroup V := fun s => (E.lat s).comap e.toLinearMap.toAddMonoidHom
  have hΓ : ∀ s v, v ∈ Γ s ↔ e v ∈ E.lat s := fun _ _ => Iff.rfl
  obtain ⟨E', h⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V).1 Γ
    ⟨fun s hs a ha v hv => by
        rw [hΓ, map_smul]
        exact hE.1 s hs a ha _ hv,
      fun s t hs ht v hv => by
        obtain ⟨m, hm⟩ := hE.2 s t hs ht _ ((hΓ s v).1 hv)
        exact ⟨m, by rw [hΓ, map_smul]; exact hm⟩⟩
    fun s hs => locFree_comap _ _ e _ (hΓ s) (hE' s hs)
  refine ⟨E', fun s hs v => ?_⟩
  rw [h s hs, hΓ, he]
  constructor
  · intro hv
    exact ⟨_, hv, (smul_inv_smul₀ hc v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [inv_smul_smul₀ hc]
end PositivityTheory.Xgn.A_bundle_ops
