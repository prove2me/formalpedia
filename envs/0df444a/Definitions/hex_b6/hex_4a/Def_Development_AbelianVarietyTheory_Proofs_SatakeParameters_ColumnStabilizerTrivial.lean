-- Prove2me | Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:46.830831+00:00
-- url     : https://prove2.me/theorems/b64aba2c-1f09-55bb-8f95-d40b745ef3d5
-- title:
--   Column Stabilizer Trivial
-- statement:
--   Definitions and structural lemmas for Column Stabilizer Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnStabilizerTrivial.lean

import Mathlib
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
noncomputable section
namespace GlobalTheory.Proof.ColumnStabilizerTrivial
section Concrete
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Concrete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Proof.ColumnStabilizerTrivial


