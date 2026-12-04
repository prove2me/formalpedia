-- Prove2me | solution 1 for GlobalTheory.DatumLaw.IsMul.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:23.722152+00:00
-- url     : https://prove2.me/submissions/95bd0358-ef05-4465-9b1f-f67470d53957

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_4f.hex_3f.Thm_GlobalTheory_SymLevelInv_intAt_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}
namespace GlobalTheory.DatumLaw
namespace IsMul
theorem _root_.solution (h : IsMul n A B C) (hA : IntM P b n A) (hB : IntM P n a B) {p p' : ℕ} (hp : p < b) (hp' : p' < a)
    (hd : ∀ l, l < n → IntAt P (A p l / (qOf P : E)) ∨ IntAt P (B l p' / (qOf P : E))) :
    IntAt P (C p p' / (qOf P : E)) := by
  rw [h, Finset.sum_div]
  refine SymLevelInv.intAt_sum P _ _ fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases hd l hl with h1 | h1
  · rw [← div_mul_eq_mul_div]
    exact h1.mul (hB l p' hl hp')
  · rw [mul_div_assoc]
    exact (hA p l hp hl).mul h1
end IsMul
end GlobalTheory.DatumLaw
