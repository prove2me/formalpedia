-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFibre.lie_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:30:37.26193+00:00
-- url     : https://prove2.me/submissions/5b69d945-ce42-46ce-98b4-76894a655db3

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_6f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHermitianBundle
import Theorems.hex_82.hex_9b.Thm_GlobalTheory_T_lie_model_isBaseChange
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFibre
open GroundTheory.Heights₂.Heights NumberField.ComplexEmbedding
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFibre
theorem _root_.solution [IsCommMonObj G] [Smooth G.hom] {R C : Type} [CommRing R] [CommRing C] (c : R →+* C) {x : Sp R ⟶ X}
    {E : Type} [AddCommGroup E] [Module R E] {V : Type} [AddCommGroup V] [Module C V]
    (MB : LieModel G x E) (Mz : LieModel G (spMap c ≫ x) V) (j : E →ₛₗ[c] V)
    (hj : ∀ e, MB.Lifts c (𝟙 G.left) e (Mz.pt (j e)))
    {Q : Type} [AddCommGroup Q] [Module C Q] (g : E →ₛₗ[c] Q) :
    ∃ g' : V →ₗ[C] Q, (∀ e, g' (j e) = g e) ∧ ∀ g₂ : V →ₗ[C] Q, (∀ e, g₂ (j e) = g e) → g₂ = g' := by
  letI : Algebra R C := c.toAlgebra
  letI : Module R V := Module.compHom V c
  letI : Module R Q := Module.compHom Q c
  haveI : IsScalarTower R C V := ⟨fun a b v => by
    change (c a * b) • v = c a • (b • v)
    exact mul_smul _ _ _⟩
  haveI : IsScalarTower R C Q := ⟨fun a b v => by
    change (c a * b) • v = c a • (b • v)
    exact mul_smul _ _ _⟩
  let j' : E →ₗ[R] V :=
    { toFun := j
      map_add' := j.map_add
      map_smul' := fun a e => j.map_smulₛₗ a e }
  let g₀ : E →ₗ[R] Q :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a e => g.map_smulₛₗ a e }
  have hb : IsBaseChange C j' := GlobalTheory.T.lie_model_isBaseChange X G R C x E V MB Mz j' hj
  exact ⟨hb.lift g₀, fun e => hb.lift_eq g₀ e, fun g₂ h2 =>
    hb.algHom_ext' _ _ (LinearMap.ext fun e => (h2 e).trans (hb.lift_eq g₀ e).symm)⟩
end GlobalTheory.CompanionTheory.Ar.LieFibre
