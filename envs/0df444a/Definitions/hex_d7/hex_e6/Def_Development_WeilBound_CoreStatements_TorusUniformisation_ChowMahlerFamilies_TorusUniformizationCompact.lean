-- Prove2me | Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:13.807529+00:00
-- url     : https://prove2.me/theorems/d7e6c49f-81e0-5651-90e3-ba7a10742170
-- title:
--   Torus Uniformization Compact
-- statement:
--   Definitions and structural lemmas for Torus Uniformization Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorusUniformizationCompact.lean

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
namespace PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
def ev {S : Scheme.{0}} (U : S.Opens) (z : Sp ℂ ⟶ S) (hz : centre z ∈ U) : Γ(S, U) →+* ℂ :=
  (S.presheaf.germ U (centre z) hz ≫ Scheme.stalkClosedPointTo z).hom
def bdd {S : Scheme.{0}} {β : Type} (F : Filter β) (p : β → (Sp ℂ ⟶ S)) (U : S.Opens) : Subring Γ(S, U) where
  carrier := {t | ∃ C : ℝ, ∀ᶠ i in F, ∀ h : centre (p i) ∈ U, ‖ev U (p i) h t‖ ≤ C}
  mul_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A * B, ?_⟩
    filter_upwards [hA, hB] with i h1 h2 h
    rw [map_mul, norm_mul]
    exact mul_le_mul (h1 h) (h2 h) (norm_nonneg _) ((norm_nonneg _).trans (h1 h))
  one_mem' := ⟨1, Eventually.of_forall fun i h => by simp⟩
  add_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B, ?_⟩
    filter_upwards [hA, hB] with i h1 h2 h
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h1 h) (h2 h))
  zero_mem' := ⟨0, Eventually.of_forall fun i h => by simp⟩
  neg_mem' := by
    rintro a ⟨A, hA⟩
    refine ⟨A, ?_⟩
    filter_upwards [hA] with i h1 h
    rw [map_neg, norm_neg]
    exact h1 h
section Chart
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {κ : Type} {x : κ → Ω}
def Best (ξ : Sp Ω ⟶ X) (x : κ → Ω) (c : κ) (z : Sp ℂ ⟶ X) : Prop :=
  x c ≠ 0 ∧ ∀ j, ∃ r : ℂ, ValAt ξ z (x j / x c) r ∧ ‖r‖ ≤ 1
end Chart
end PositivityTheory.Xgn.TorusUniformizationCompact
end


