-- Prove2me | Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpFamMemFunMod
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpFamMemFunMod
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:11.994536+00:00
-- url     : https://prove2.me/theorems/f3ed28d5-40d0-52d3-9b1f-d34c09695ea4
-- title:
--   Cmp Fam Mem Fun Mod
-- statement:
--   Definitions and structural lemmas for Cmp Fam Mem Fun Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmpFamMemFunMod.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
namespace CmpMem
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf}
variable {X : Fields} (T : PlTie X P) {n : ℕ} (hn : n = P.m + 1) {lam : X.Tau → DomWeight n} {c : ℤ}
variable {S : GSD X.K} (Y : PSys X n p lam S)
end CmpMem
end GlobalTheory.GO


