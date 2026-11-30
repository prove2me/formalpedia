-- Prove2me | Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:49:13.11013+00:00
-- url     : https://prove2.me/theorems/5c0bbdc9-3555-5ff6-9759-4ca134252729
-- title:
--   Cover Roots Sch
-- statement:
--   Definitions and structural lemmas for Cover Roots Sch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]
theorem top_le_iff (x : Sp F ⟶ X) (U : X.Opens) : ⊤ ≤ x ⁻¹ᵁ U ↔ centre x ∈ U :=
  ⟨fun h => h (show IsLocalRing.closedPoint F ∈ (⊤ : (Sp F).Opens) from trivial),
    fun h => (Scheme.preimage_eq_top_of_closedPoint_mem x h).ge⟩
def val (x : Sp F ⟶ X) (U : X.Opens) (h : centre x ∈ U) : Γ(X, U) →+* F :=
  (Scheme.stalkClosedPointTo x).hom.comp (X.presheaf.germ U (centre x) h).hom
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {z : Sp ℂ ⟶ X}
variable {K : Type} {J : K → Type} {y : (Σ k, J k) → Ω}
end SheetDecomposition.CovSch


