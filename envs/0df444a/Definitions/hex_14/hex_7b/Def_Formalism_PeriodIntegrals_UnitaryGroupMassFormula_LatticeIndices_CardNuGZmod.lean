-- Prove2me | Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:50:14.34057+00:00
-- url     : https://prove2.me/theorems/147b746f-4183-4502-a37d-385fc297e379
-- title:
--   Card Nu GZmod
-- statement:
--   Definitions and structural lemmas for Card Nu GZmod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean

import Definitions.hex_75.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_Block31OfBlocks
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Theorems.hex_28.hex_0e.Thm_MassDataIdxStIm_gpUni
import Theorems.hex_6b.hex_c8.Thm_MassDataIdxStIm_gpUnit
import Theorems.hex_f2.hex_ee.Thm_MassDataIdxStIm_par_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxStIm
open Matrix
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
open Formalism.FourierDecayAlt.S3 Formalism.L2.SG.TypedSets
variable {A : Type} [CommRing A] {r k : ℕ}
def parGEquiv {P : Matrix (Fin k) (Fin k) A → Prop} (hP : GP P) :
    parG (r := r) hP ≃ {x : Matrix (Idx r k) (Idx r k) A // Par P x} where
  toFun g := ⟨(g : GL (Idx r k) A), g.2⟩
  invFun x := ⟨Matrix.GeneralLinearGroup.mk'' x.1 (par_det hP x.2), x.2⟩
  left_inv g := by ext; rfl
  right_inv x := rfl
abbrev nuG (A : Type) [CommRing A] (r k : ℕ) : Subgroup (GL (Idx r k) A) := parG (r := r) (gpUni (A := A) (k := k))
abbrev sG (A : Type) [CommRing A] (r k : ℕ) : Subgroup (GL (Idx r k) A) := parG (r := r) (gpUnit (A := A) (k := k))
end MassDataIdxStIm


