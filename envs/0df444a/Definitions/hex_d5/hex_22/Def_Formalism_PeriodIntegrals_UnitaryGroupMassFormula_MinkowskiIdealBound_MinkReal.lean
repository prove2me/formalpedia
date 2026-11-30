-- Prove2me | Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:15:03.703176+00:00
-- url     : https://prove2.me/theorems/d522dd47-4aac-5a69-88a8-91e25f95da75
-- title:
--   Mink Real
-- statement:
--   Definitions and structural lemmas for Mink Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace PIW.MinkowskiIdealBound.MinkR
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
def rmulL (M : Matrix (Fin 2) (Fin 2) (mixedSpace F)) :
    (Fin 2 → mixedSpace F) →ₗ[ℝ] (Fin 2 → mixedSpace F) :=
  (Matrix.toLin' M.transpose).restrictScalars ℝ
def bW : Basis (Σ _ : Fin 2, Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (Fin 2 → mixedSpace F) :=
  Pi.basis fun _ => latticeBasis F
instance bsW : BorelSpace (Fin 2 → mixedSpace F) := Pi.borelSpace
def B1 (F : Type) [Field F] [NumberField F] : Set (Fin 2 → mixedSpace F) :=
  Set.pi Set.univ fun _ : Fin 2 => convexBodyLT F (fun _ => 1)
end PIW.MinkowskiIdealBound.MinkR
end


