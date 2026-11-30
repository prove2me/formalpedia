-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.exists_best
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:26.563397+00:00
-- url     : https://prove2.me/submissions/f81b7e72-8d4e-46e5-b8f3-ee11e022ae79

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_exists
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_mul
import Theorems.hex_5a.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_ne_zero
import Theorems.hex_a3.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_one
import Theorems.hex_99.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_unique
import Theorems.hex_e5.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv__0bab5998ece9
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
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
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {κ : Type} {x : κ → Ω}
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution [Finite κ] (hall : ∀ q : X, genPt ξ ⤳ q) (tie : CoordTie ℤ ξ x) (z : Sp ℂ ⟶ X) :
    ∃ c, Best ξ x c z := by
  obtain ⟨c₀, h0, hreg⟩ := tie.cover ⟨centre z, hall _⟩
  choose r hr using fun j => ArchB.val_exists (z := z) (hreg j)
  have : Nonempty κ := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun j => ‖r j‖
  have h1 : r c₀ = 1 := by
    have := hr c₀
    rw [div_self h0] at this
    exact ArchB.val_unique tie.gen this (ArchB.val_one (hall _))
  have hpos : 0 < ‖r c‖ := by
    have := hc c₀
    rw [h1, norm_one] at this
    linarith
  have hne : r c ≠ 0 := norm_pos_iff.1 hpos
  have hx : x c ≠ 0 := (div_ne_zero_iff.1 (ArchB.val_ne_zero tie.gen (r := Units.mk0 _ hne) (hr c))).1
  refine ⟨c, hx, fun j => ⟨r j * (r c)⁻¹, ?_, ?_⟩⟩
  · have h := ArchB.val_mul (hr j) (ArchB.val_inv₀ hne (hr c))
    convert h using 1
    field_simp
  · rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hpos]
    exact hc j
end PositivityTheory.Xgn.TorusUniformizationCompact
