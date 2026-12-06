-- Prove2me | Definitions.hex_35.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterFiniteExtension
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterFiniteExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:01:27.097636+00:00
-- url     : https://prove2.me/theorems/359714dd-ab5b-5a89-80ed-8924e5e19af1
-- title:
--   Local Character Finite Extension
-- statement:
--   Definitions and structural lemmas for Local Character Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterFiniteExtension.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_30.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOne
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
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
namespace GlobalTheory.CompanionTheory.HeckeChar
end GlobalTheory.CompanionTheory.HeckeChar


