-- Prove2me | solution 1 for GlobalTheory.TopInv.intAt_div_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:44.914361+00:00
-- url     : https://prove2.me/submissions/3c7430bb-caea-4036-bbe0-29ec28b85460

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution (hq0 : (q : E) ≠ 0) {a b : ℕ} (h : a ≤ b) {z : E} (hz : IntAt P (z / (q : E) ^ b)) :
    IntAt P (z / (q : E) ^ a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have := IntAt.mul (intAt_nat (P := P) (q ^ c)) hz
  convert this using 1
  push_cast
  field_simp
  ring
end GlobalTheory.TopInv
