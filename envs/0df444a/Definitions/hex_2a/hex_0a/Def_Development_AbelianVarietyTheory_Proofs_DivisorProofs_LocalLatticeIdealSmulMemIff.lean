-- Prove2me | Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:59:28.95825+00:00
-- url     : https://prove2.me/theorems/2a0a7f14-c07e-58e0-b728-4e649fea3147
-- title:
--   Local Lattice Ideal Smul Mem Iff
-- statement:
--   Definitions and structural lemmas for Local Lattice Ideal Smul Mem Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
namespace GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.TamOne.IdealLoc


