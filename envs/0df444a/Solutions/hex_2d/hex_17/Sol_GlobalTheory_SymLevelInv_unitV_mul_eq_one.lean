-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.unitV_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:00:36.690515+00:00
-- url     : https://prove2.me/submissions/a0bb1af3-2043-4982-96dc-5ff6f4603c08

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem solution {K : Type} [Field K] (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a b : E}
    (h : redP P a * redP P b = 1) : unitV χ a * unitV χ b = 1 := by
  have ha : IsUnit (redP P a) := ⟨Units.mkOfMulEqOne _ _ h, rfl⟩
  have hb : IsUnit (redP P b) := ⟨Units.mkOfMulEqOne _ _ ((mul_comm _ _).trans h), rfl⟩
  have hu : ha.unit * hb.unit = 1 := Units.ext (by simpa using h)
  rw [unitV, unitV, dif_pos ha, dif_pos hb, ← Units.val_mul, ← map_mul, hu, map_one, Units.val_one]
