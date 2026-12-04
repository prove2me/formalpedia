-- Prove2me | Definitions.hex_34.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSix
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSix
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:33:38.462348+00:00
-- url     : https://prove2.me/theorems/34c49e17-e7fc-5408-b3d3-bd5ec922bb53
-- title:
--   Local Character Induced Tied Six
-- statement:
--   Definitions and structural lemmas for Local Character Induced Tied Six, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterInducedTiedSix.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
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
namespace GlobalTheory.CompanionTheory.DeRhamChar
open Module GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
section
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)
end
end GlobalTheory.CompanionTheory.DeRhamChar


