-- Prove2me | Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:30.443834+00:00
-- url     : https://prove2.me/theorems/837f5779-99f3-5964-a133-ca9ab7f78f6b
-- title:
--   Unique Embedding Extension
-- statement:
--   Definitions and structural lemmas for Unique Embedding Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniqueEmbeddingExtension.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace GlobalTheory.CompanionTheory.EmbUniq
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [NumberField E]
def toKw {Ω : Type} [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) : E →+* ↥Bw.Kw.1 :=
  (Bw.j.comp (algebraMap E Ω)).codRestrict Bw.Kw.1 Bw.j_E
end GlobalTheory.CompanionTheory.EmbUniq


