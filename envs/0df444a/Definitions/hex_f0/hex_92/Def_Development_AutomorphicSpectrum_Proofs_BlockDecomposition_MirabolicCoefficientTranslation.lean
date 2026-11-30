-- Prove2me | Definitions.hex_f0.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientTranslation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientTranslation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:23:54.935537+00:00
-- url     : https://prove2.me/theorems/f092a6e6-c01c-5edb-a221-a2f906e3f9c1
-- title:
--   Mirabolic Coefficient Translation
-- statement:
--   Definitions and structural lemmas for Mirabolic Coefficient Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCoefficientTranslation.lean

import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
namespace GlobalTheory.CompanionTheory.MirPair
section Alg
variable {k : Type} [Field k]
end Alg
section Rep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
end Rep
end GlobalTheory.CompanionTheory.MirPair
end


