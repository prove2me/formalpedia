-- Prove2me | Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:01.01479+00:00
-- url     : https://prove2.me/theorems/fbdcef03-7331-52bd-8937-391d766882a5
-- title:
--   Leading Minor Full Eq Prod
-- statement:
--   Definitions and structural lemmas for Leading Minor Full Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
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
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
def kk (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (c : Fin r) : E :=
  ∑ a, cz' F F' a * (Pm F F')⁻¹ c a
def Um (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : Matrix (Fin (r + 1)) (Fin (r + 1)) E :=
  Matrix.of fun c b => if b = Fin.last r then Fin.snoc (α := fun _ => E) (kk F F') 1 c
    else if c = b then 1 else 0
def gv (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : Fin (r + 1) → S.V :=
  Fin.snoc (α := fun _ => S.V) F'.e (zt' F F')
end PI.CntNotPosW


