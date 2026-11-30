-- Prove2me | Definitions.hex_36.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:58:57.451159+00:00
-- url     : https://prove2.me/theorems/36333eb1-d541-59b9-ae26-2402a522e056
-- title:
--   Flat Sat
-- statement:
--   Definitions and structural lemmas for Flat Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FlatSat.lean

import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace LevelTowerAlt
def FlatSat : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L]
    (t' : SAB H (Sp (𝓞 L))) (tB : SAB H (Sp L)) (_ : SABMap tB t' (spMap (algebraMap (𝓞 L) L)))
    (B : HermitianBundle.{0} L) (MB : LieModel t'.G (𝟙 _) B.carrier) (ρM : 𝓞 E →+* Module.End (𝓞 L) B.carrier)
    (s₁ s₂ : 𝓞 E →+* 𝓞 L), IsPrincipal tB → IsFibre (HodgeIP t'.G t'.PP.L) (𝟙 _) B MB → MB.IsActOf t'.act.act ρM →
    (∃ (ρ : L) (p' q' : ℕ), ρ ^ 2 = -(H.d : L) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (g : L →+* k) (τ : 𝓞 E →+* k),
      (τ H.rt = g ρ → LieMult tB.act (spMap g) τ p') ∧ (τ H.rt ≠ g ρ → LieMult tB.act (spMap g) τ q')) →
    Function.Injective s₁ → (∀ (e : L →+* ℂ) (a : 𝓞 E), e (s₂ a : L) = starRingEnd ℂ (e (s₁ a : L))) →
    |B.normDegree (eigSp ρM s₁) - B.normDegree (eigSp ρM s₂)| ≤
      C * ((B.rank (eigSp ρM s₁) : ℝ) + B.rank (eigSp ρM s₂)) * (1 + Real.log (hostRd E) + |hostLval H|)
end LevelTowerAlt


