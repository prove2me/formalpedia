-- Prove2me | Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:58.127094+00:00
-- url     : https://prove2.me/theorems/0de3afd0-7074-5ae5-8c66-9055fdd1251f
-- title:
--   Val At Of Under
-- statement:
--   Definitions and structural lemmas for Val At Of Under, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValAtOfUnder.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_f9.hex_ef.Thm_GlobalTheory_Mem_Chr_IdlFact_valAt_ne_zero
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul


set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
namespace GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Classical in

def valAt (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (y : Fv F v ⊗[F] E) : WithZero (Multiplicative ℤ) :=
  if h : w.under (𝓞 F) = v then Valued.v (toCompl h y) else 1
def ordAt (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (x : (Fv F v ⊗[F] E)ˣ) : ℤ := -WithZero.log (valAt v w x.1)
theorem valAt_ne_zero (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (x : (Fv F v ⊗[F] E)ˣ) : valAt v w x.1 ≠ 0 := by
  unfold valAt
  split_ifs with h
  · exact (Valuation.ne_zero_iff _).2 (x.isUnit.map (toCompl h)).ne_zero
  · exact one_ne_zero
theorem valAt_eq_exp (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (x : (Fv F v ⊗[F] E)ˣ) :
    valAt v w x.1 = WithZero.exp (-ordAt v w x) := by
  rw [ordAt, neg_neg, WithZero.exp_log (valAt_ne_zero v w x)]
theorem valAt_mul (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (y z : Fv F v ⊗[F] E) :
    valAt v w (y * z) = valAt v w y * valAt v w z := by
  unfold valAt
  split_ifs with h
  · rw [map_mul, map_mul]
  · rw [mul_one]
theorem ordAt_mul (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) (x y : (Fv F v ⊗[F] E)ˣ) :
    ordAt v w (x * y) = ordAt v w x + ordAt v w y := by
  have h := valAt_mul v w x.1 y.1
  rw [← Units.val_mul, valAt_eq_exp, valAt_eq_exp, valAt_eq_exp, ← WithZero.exp_add] at h
  have := WithZero.exp_injective h
  linarith
theorem ordAt_one (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) : ordAt v w (1 : (Fv F v ⊗[F] E)ˣ) = 0 := by
  have h := ordAt_mul v w 1 1
  rw [mul_one] at h
  linarith
def ordHom (v : Pl F) :
    (Fv F v ⊗[F] E)ˣ →* Multiplicative (Formalism.L2.Host.aboveF (L := E) F v → ℤ) where
  toFun x := Multiplicative.ofAdd fun w => ordAt v w.1 x
  map_one' := by
    rw [← ofAdd_zero]
    exact congrArg Multiplicative.ofAdd (funext fun w => ordAt_one v w.1)
  map_mul' x y := by
    rw [← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (funext fun w => ordAt_mul v w.1 x y)
end GlobalTheory.UnrTate
end


