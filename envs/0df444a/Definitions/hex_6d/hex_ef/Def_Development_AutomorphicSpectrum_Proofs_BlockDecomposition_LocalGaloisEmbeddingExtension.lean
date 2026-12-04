-- Prove2me | Definitions.hex_6d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtension
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:35.638688+00:00
-- url     : https://prove2.me/theorems/6defd1d7-5a5b-561b-a4a0-253f7d0f6941
-- title:
--   Local Galois Embedding Extension
-- statement:
--   Definitions and structural lemmas for Local Galois Embedding Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGaloisEmbeddingExtension.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical Topology
namespace GlobalTheory.CompanionTheory.EmbBridge
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.EmbBridge
namespace GlobalTheory.CompanionTheory.EmbBridge
end GlobalTheory.CompanionTheory.EmbBridge


