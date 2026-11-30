-- Prove2me | solution 1 for SheetDecomposition.CovSch.valAt_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:06.717626+00:00
-- url     : https://prove2.me/submissions/fcb87a85-ea6c-4349-8c39-f51e5b94a958

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Theorems.hex_b4.hex_17.Thm_P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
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
open SheetDecomposition SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {z : Sp ℂ ⟶ X}
namespace SheetDecomposition.CovSch
theorem _root_.solution (hz : genPt ξ ⤳ centre z) (U : X.Opens) (h : centre z ∈ U) (hg : centre ξ ∈ U) (s : Γ(X, U)) :
    ValAt ξ z (val ξ U hg s) (val z U h s) :=
  ⟨hz, X.presheaf.germ U (centre z) h s, genMap_germ' ⟨centre z, hz⟩ U h hg s, rfl⟩
end SheetDecomposition.CovSch
