-- Prove2me | solution 1 for GlobalTheory.CellDec.Unimod.fil_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:02:11.901846+00:00
-- url     : https://prove2.me/submissions/c1dcec88-7d15-43e5-9aa9-e41911f5e02b

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_9f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureInverseInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.Unimod
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.CellDec.Unimod
theorem _root_.solution {k : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : Fil k X) (hY : Fil k Y) : Fil k (X - Y) :=
  fun i j h => by rw [Matrix.sub_apply, hX i j h, hY i j h, sub_zero]
end GlobalTheory.CellDec.Unimod
