-- Prove2me | solution 1 for SheetDecomposition.CovSch.val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:31.611529+00:00
-- url     : https://prove2.me/submissions/a88da356-2b5b-438a-83aa-35c0fdbe15f6

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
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
namespace SheetDecomposition.CovSch
theorem _root_.solution (x : Sp F ⟶ X) (U : X.Opens) (h : centre x ∈ U) (s : Γ(X, U)) :
    val x U h s = (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom ((x.appLE U ⊤ ((top_le_iff x U).2 h)).hom s) := by
  have := congrArg (fun φ => φ.hom s) (Scheme.germ_stalkClosedPointTo x U h)
  exact this
end SheetDecomposition.CovSch
