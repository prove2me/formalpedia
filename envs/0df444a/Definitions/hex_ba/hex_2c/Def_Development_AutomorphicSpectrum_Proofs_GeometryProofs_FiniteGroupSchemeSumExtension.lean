-- Prove2me | Definitions.hex_ba.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtension
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:21.925335+00:00
-- url     : https://prove2.me/theorems/ba2c98b6-3d50-510a-bf94-2e7ac11929cb
-- title:
--   Finite Group Scheme Sum Extension
-- statement:
--   Definitions and structural lemmas for Finite Group Scheme Sum Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteGroupSchemeSumExtension.lean

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_fc.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_scaleGen_isGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
def FG.scaled {X Y : Scheme.{0}} {M : LB X} (hM : M.IsLB) (a : FG M Y) (c : Γ(Y, ⊤)ˣ) : FG M Y :=
  ⟨a.K, a.φ, a.ε, scaleGen a.t c, scaleGen_isGen hM a.t a.ht c⟩
end GlobalTheory.CompanionTheory.Ar.Sl.Transl


