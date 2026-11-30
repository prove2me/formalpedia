-- Prove2me | Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:16:47.236848+00:00
-- url     : https://prove2.me/theorems/da482f72-a56d-5a98-895d-7ba3f60d883f
-- title:
--   Base Unif Vec A
-- statement:
--   Definitions and structural lemmas for Base Unif Vec A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifVecA.lean

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_15.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConj
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FibreMove GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'}
  {f : X' ⟶ X} {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] {R : RiemLat E g Λ}
structure GoodExp (t : SAB H X) (z : Sp ℂ ⟶ X) (R : RiemLat E g Λ) (h : (Fin g → ℂ) → Fin g → ℂ)
    (e : (Fin g → ℂ) → (Sp ℂ ⟶ t.G.left)) : Prop where
  hol : IsHolTo Set.univ e
  vert : ∀ ζ, e ζ ≫ t.G.hom = z
  zero : e 0 = (1 : Over.mk z ⟶ t.G).left
  uniq : ∀ w₁ w₂ u, IsDerivAt0 e w₁ u → IsDerivAt0 e w₂ u → w₁ = w₂
  onto : ∀ u : Sp (DualNumber ℂ) ⟶ t.G.left, u ≫ t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ z →
    spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ u = e 0 → ∃ w, IsDerivAt0 e w u
  lat : ∀ (A₀ : Type) (x : A₀ → Fin g → ℂ) (v : A₀ → (epsAt z ⟶ t.G)), (∀ a, IsDerivAt0 e (h (x a)) (v a).left) →
    FibreLatVec t z R x v
variable {h : (Fin g → ℂ) → Fin g → ℂ}
end SheetDecomposition


