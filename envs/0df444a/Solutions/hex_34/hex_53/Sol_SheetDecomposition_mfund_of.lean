-- Prove2me | solution 1 for SheetDecomposition.mfund_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:29:58.912562+00:00
-- url     : https://prove2.me/submissions/40c2ab08-ea5a-4641-8b41-dd32d63df68f

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
import Theorems.hex_36.hex_e3.Thm_SheetDecomposition_InLevel_free
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace SheetDecomposition
theorem _root_.solution {H : Host E} {l : Level H} {D : Datum H} {Ψ : Type} [Fintype Ψ] {j j' n g N : ℕ}
    {F : UnivFam E Ψ j j' n g D.La} {Γ : Subgroup (D.La ≃ₗ[𝓞 E] D.La)} {FF : Set (Fin n → ℂ)}
    (hF : F.form = D.EF ∨ F.form = -D.EF) (hΓ : ∀ γ, γ ∈ Γ ↔ InLevel l D γ) (hFF : F.IsFundSet Γ FF)
    {e : D.La →ₗ[𝓞 E] (Fin N → E)} (hL : IsLat (LinearMap.range e)) {Γm : Subgroup (GL (Fin N) E)}
    {ρ : GL (Fin N) E → Ψ → Matrix (Sg j j') (Sg j j') ℂ} {Z : (Fin n → ℂ) → Fin n → ℂ}
    (hZ : Set.BijOn Z (ballDom F.q) (ballDom F.q)) (hm : MeasurableSet (Z '' FF))
    (hq : ∀ γ ∈ Γm, ∀ δ : D.La ≃ₗ[𝓞 E] D.La, (∀ x, e (δ x) = (γ : Matrix (Fin N) (Fin N) E) *ᵥ e x) →
      ∀ t ∈ ballDom F.q, ∀ t' ∈ ballDom F.q, ((F.R t).EqvBy (F.R t') δ ↔ Z t' = moebBall F.q (ρ γ) (Z t)))
    (h1 : ∀ γ ∈ Γm, ∃ δ, InLevel l D δ ∧ ∀ x, e (δ x) = (γ : Matrix (Fin N) (Fin N) E) *ᵥ e x)
    (h2 : ∀ δ, InLevel l D δ → ∃ γ ∈ Γm, ∀ x, e (δ x) = (γ : Matrix (Fin N) (Fin N) E) *ᵥ e x) :
    MFund F.q ρ Γm (Z '' FF) := by
  refine ⟨hm, ?_, fun s hs => ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hZ.mapsTo (hFF.2.1 ht)
  · obtain ⟨t, ht, rfl⟩ := hZ.surjOn hs
    obtain ⟨t', ht', δ, hδ, he⟩ := hFF.2.2.1 t ht
    obtain ⟨γ, hγ, hx⟩ := h2 δ ((hΓ δ).1 hδ)
    exact ⟨γ, hγ, t', ht', (hq γ hγ δ hx t ht t' (hFF.2.1 ht')).1 he⟩
  · rintro _ ⟨t, ht, rfl⟩ γ hγ ⟨t', ht', he⟩
    obtain ⟨δ, hδ, hx⟩ := h1 γ hγ
    have h3 := (hq γ hγ δ hx t (hFF.2.1 ht) t' (hFF.2.1 ht')).2 he
    obtain rfl := hFF.2.2.2 t ht t' ht' ⟨δ, (hΓ δ).2 hδ, h3⟩
    have h4 := hδ.free (F.R t) (by rw [F.form_eq]; exact hF) h3
    have h5 : Matrix.toLin' (γ : Matrix (Fin N) (Fin N) E) = LinearMap.id := by
      refine LinearMap.ext_on hL.2 ?_
      rintro _ ⟨x, rfl⟩
      rw [Matrix.toLin'_apply, ← hx, h4]
      rfl
    exact Units.ext (Matrix.toLin'.injective (h5.trans Matrix.toLin'_one.symm))
end SheetDecomposition
