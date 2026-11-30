-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.idn_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:53:55.414643+00:00
-- url     : https://prove2.me/submissions/1d04895b-ccd2-4564-8f75-5e38d6bce43a

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_ZJ_GenericWt_open_rep
import Theorems.hex_f3.hex_2a.Thm_GlobalTheory_ZJ_GenericWt_spread_eq
import Theorems.hex_52.hex_8e.Thm_GlobalTheory_ZJ_GenericWt_le_comp
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ZJ_GenericWt_ev_comp
import Theorems.hex_1c.hex_bf.Thm_GlobalTheory_ZJ_GenericWt_inK_comp
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_ZJ_GenericWt_one_le
import Theorems.hex_81.hex_88.Thm_GlobalTheory_ZJ_GenericWt_exists_universal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] {C : Charts G.left} {a a' : {i // C.wt i = C.c₀}}
  (he : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) {Sg : Set (Sp R)} (hD : Dense Sg)
include he hD
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution (p : Γ(G.left, C.W a)) (v : Γ(G.left, C.W a'))
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      ∀ T : Over (Sp K), Idn C a a' p v (Over.mk (T.hom ≫ t)))
    (T : Over (Sp (FractionRing R))) : Idn C a a' p v (Over.mk (T.hom ≫ Out.jK R)) := by
  obtain ⟨Z, k₀, g₀, _, _, hk, hg, u⟩ := exists_universal C a a' he
  obtain ⟨Z₁, z, _, _, hz, u₁⟩ := open_rep Z ((k₀ * g₀).left ⁻¹ᵁ C.W a')
  have hm : ⊤ ≤ ((z ≫ k₀) * (z ≫ g₀)).left ⁻¹ᵁ C.W a' := by
    rw [← MonObj.comp_mul]; exact hz
  have hk₁ := inK_comp z hk
  have hg₁ := le_comp z rfl hg
  intro k g hk' h₁ h₂ hg' h₃
  obtain ⟨φ, rfl, rfl⟩ := u _ k g hk' hg'
  obtain ⟨ψ, rfl⟩ := u₁ _ φ (by rw [← MonObj.comp_mul] at h₃; exact h₃)
  have key := spread_eq Z₁ hD
    ((((z ≫ k₀) * (z ≫ g₀)).left.appLE _ ⊤ hm).hom v * ((1 : Z₁ ⟶ G).left.appLE _ ⊤ (one_le he _)).hom p)
    (((z ≫ k₀).left.appLE _ ⊤ hk₁.1).hom p * ((z ≫ g₀).left.appLE _ ⊤ hg₁).hom v) (fun x hx => by
      obtain ⟨K, _, t, ht, h⟩ := H x hx
      refine ⟨K, inferInstance, t, ht, fun T χ => ?_⟩
      have e := (MonObj.comp_mul χ (z ≫ k₀) (z ≫ g₀)).symm
      rw [map_mul, map_mul, ev_comp χ e hm (le_comp χ e hm),
        ev_comp χ (MonObj.comp_one χ).symm (one_le he _) (one_le he _),
        ev_comp χ rfl hk₁.1 (le_comp χ rfl hk₁.1), ev_comp χ rfl hg₁ (le_comp χ rfl hg₁)]
      exact h T _ _ (inK_comp χ hk₁) _ _ _ _) T ψ
  rwa [map_mul, map_mul, ev_comp ψ (by rw [MonObj.comp_mul, Category.assoc, Category.assoc]) hm h₃,
    ev_comp ψ (MonObj.comp_one ψ).symm (one_le he _) h₂, ev_comp ψ (Category.assoc _ _ _) hk₁.1 h₁,
    ev_comp ψ (Category.assoc _ _ _) hg₁ hg'] at key
end GlobalTheory.ZJ.GenericWt
