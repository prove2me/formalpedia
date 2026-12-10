-- Prove2me | Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:16:55.798755+00:00
-- url     : https://prove2.me/theorems/d9ecd79c-e1fb-5912-be4f-899b72b0d664
-- title:
--   Mem Upper Half
-- statement:
--   Definitions and structural lemmas for Mem Upper Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.StdChart
section GenB
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
end GenB
section Gen3
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Gen3
section Gen4
variable {E R : Type} [Field E] [CommRing R] {n : ℕ}
end Gen4
section Main
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)
end Main
section Main2
variable (D : D7) {n : ℕ} (χ : (AE D)ˣ →* Circle)
end Main2
end GlobalTheory.CompanionTheory.StdChart
end


