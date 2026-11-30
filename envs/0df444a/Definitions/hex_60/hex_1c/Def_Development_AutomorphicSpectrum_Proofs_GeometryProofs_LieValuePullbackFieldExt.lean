-- Prove2me | Definitions.hex_60.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExt
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:51:34.742135+00:00
-- url     : https://prove2.me/theorems/601c387c-dd1b-50f6-a164-90c9f7ca3e1f
-- title:
--   Lie Value Pullback Field Ext
-- statement:
--   Definitions and structural lemmas for Lie Value Pullback Field Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieValuePullbackFieldExt.lean

import Mathlib
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC
open GlobalTheory.CompanionTheory.Ar.RootHt.PullVal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
end GlobalTheory.CompanionTheory.Ar.LieSigma.ValBC


