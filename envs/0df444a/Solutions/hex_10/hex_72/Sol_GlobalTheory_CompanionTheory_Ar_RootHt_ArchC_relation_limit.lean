-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.relation_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:50.419738+00:00
-- url     : https://prove2.me/submissions/3defe2da-270e-4af4-8c53-12750af532eb

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_94.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_val_aeval
import Theorems.hex_10.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_val_segre
import Theorems.hex_99.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_unique
import Theorems.hex_38.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_zero
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution (hall : ∀ q : X, genPt ξ ⤳ q) (hξ : IsCptGen ξ) (c : (k : K) → J k)
    {w : (Σ k, J k) → ℂ} (hw : w ∈ closure {w' : (Σ k, J k) → ℂ | ∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w'})
    (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (P : MvPolynomial ((k : K) → J k) ℤ)
    (hP : MvPolynomial.aeval (fun c' : (k : K) → J k => (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩) P = 0) :
    MvPolynomial.aeval (fun c' => segreRatio c c' w) P = 0 := by
  by_contra hne
  have hρ : ∀ c', ContinuousAt (fun v : (Σ k, J k) → ℂ => segreRatio c c' v) w := fun c' =>
    tendsto_finset_prod _ fun k _ =>
      ContinuousAt.div (continuous_apply _).continuousAt (continuous_apply _).continuousAt (hc k)
  have hcont : ContinuousAt (fun v : (Σ k, J k) → ℂ => MvPolynomial.aeval (fun c' => segreRatio c c' v) P) w := by
    have e : (fun v : (Σ k, J k) → ℂ => MvPolynomial.aeval (fun c' => segreRatio c c' v) P) =
        fun v => MvPolynomial.eval (fun c' => segreRatio c c' v) (MvPolynomial.map (algebraMap ℤ ℂ) P) := by
      funext v
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rw [e]
    exact ContinuousAt.comp (f := fun v : (Σ k, J k) → ℂ => fun c' => segreRatio c c' v)
      (g := fun u => MvPolynomial.eval u (MvPolynomial.map (algebraMap ℤ ℂ) P))
      (MvPolynomial.continuous_eval _).continuousAt (continuousAt_pi.2 hρ)
  have h1 := hcont.eventually_ne hne
  have h2 : ∀ᶠ v : (Σ k, J k) → ℂ in 𝓝 w, ∀ k, v ⟨k, c k⟩ ≠ 0 :=
    eventually_all.2 fun k => (continuous_apply _).continuousAt.eventually_ne (hc k)
  obtain ⟨v, ⟨hv1, hv2⟩, z, hz⟩ := mem_closure_iff_nhds.1 hw _ (inter_mem h1 h2)
  have hv := val_aeval (hall (centre z)) _ _ (val_segre (hall (centre z)) hz c hv2) P
  rw [hP] at hv
  exact hv1 (val_unique hξ hv (val_zero (hall (centre z))))
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
