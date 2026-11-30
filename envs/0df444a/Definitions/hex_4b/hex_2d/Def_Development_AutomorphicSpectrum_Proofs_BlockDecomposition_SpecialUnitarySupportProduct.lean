-- Prove2me | Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:49:41.044687+00:00
-- url     : https://prove2.me/theorems/4b2db932-b974-5418-a5a8-a0b7b14ba297
-- title:
--   Special Unitary Support Product
-- statement:
--   Definitions and structural lemmas for Special Unitary Support Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
section Ring
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
end Ring
section Idem
variable {F : Type} [Field F] [NumberField F]
end Idem
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Main
end GlobalTheory.CompanionTheory.SaGen.Supp


