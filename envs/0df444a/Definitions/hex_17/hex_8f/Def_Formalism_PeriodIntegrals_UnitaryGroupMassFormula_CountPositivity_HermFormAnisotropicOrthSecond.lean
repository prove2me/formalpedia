-- Prove2me | Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:20:53.475437+00:00
-- url     : https://prove2.me/theorems/178f75e0-66a8-55e8-8627-e44c0330e349
-- title:
--   Herm Form Anisotropic Orth Second
-- statement:
--   Definitions and structural lemmas for Herm Form Anisotropic Orth Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/HermFormAnisotropicOrthSecond.lean

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
section Form
variable (S : HSpace E)
end Form
section Flags
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
def Pm (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun a b => S.hT (F.e a) (F'.e b)
def ed (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (b : Fin r) : S.V :=
  ∑ c, (Pm F F')⁻¹ c b • F'.e c
def vv (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (a : Fin r) : S.V := F.e a - ed F F' a
def cz (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (b : Fin r) : E := S.hT (ed F F' b) F.z
def zt (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : S.V := F.z - ∑ a, cz F F' a • F.e a
def cz' (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (b : Fin r) : E := S.hT (F.e b) F'.z
def zt' (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : S.V := F'.z - ∑ a, cz' F F' a • ed F F' a
def beta (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : E := S.hT (zt F F') (zt' F F')
def zt2 (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : S.V :=
  zt' F F' + (beta F F' / (T : E)) • zt F F'
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))
end Flags
end PI.CntNotPosW


