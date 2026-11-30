-- Prove2me | Definitions.hex_9b.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ThetaDiag
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ThetaDiag
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:58:07.599565+00:00
-- url     : https://prove2.me/theorems/9b70ebd4-bd47-51df-b90b-b4275f2d8a61
-- title:
--   Theta Diag
-- statement:
--   Definitions and structural lemmas for Theta Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ThetaDiag.lean

import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InvAlg
import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_eb.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools
section
variable {B E : Type} [CommRing B] [Ring E] [Algebra B E] {T : TrInv B E} {ι : Type} [Fintype ι]
  {o : ι → ι} (U : T.Units ι o) (p q : ι)
def theta : E →ₗ[B] (U.oddForm p q).Ext where
  toFun z := (U.oddForm p q).el (T.tr z)
    (cornerProj B (U.ep p) (U.ep q) z + cornerProj B (U.ep p) (U.ep q) (T.st z))
  map_add' z w := by
    apply OddForm.Ext.ext
    · simp
    · simp only [map_add, OddForm.od_el, OddForm.od_add]; abel
  map_smul' c z := by
    apply OddForm.Ext.ext
    · simp
    · simp only [map_smul, OddForm.od_el, OddForm.od_smul, RingHom.id_apply, smul_add]
variable {p q}
end


