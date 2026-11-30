-- Prove2me | Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- name    : Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:41.426547+00:00
-- url     : https://prove2.me/theorems/269ffd15-adf4-5c87-98a6-dd0e5d1959f3
-- title:
--   Cup AWCut Ev
-- statement:
--   Definitions and structural lemmas for Cup AWCut Ev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
section Comb
variable {U : Scheme.{0}} {G : Type*} [AddCommGroup G]
def bd (f : ∀ p : ℕ, Sx E p U → G) : ∀ p : ℕ, Sx E p U → G
  | 0, _ => 0
  | p + 1, y => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • f p (y.face i)
end Comb
end LateralTheory.KummerTheory.AW
end


