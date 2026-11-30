-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasModel.sum_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:48.295269+00:00
-- url     : https://prove2.me/submissions/43794081-7278-4308-a484-74b62fa69959

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Theorems.hex_b5.hex_80.Thm_GlobalTheory_LocLanglands_MeasModel_q_pos
import Theorems.hex_66.hex_ea.Thm_P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_72.hex_6b.Thm_Formalism_Q3_CMConjugation_q_pos
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_LGrp_nabs_eq_zpow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ}
namespace GlobalTheory.LocLanglands.MeasModel
theorem _root_.solution {c : kˣ} {a : ℕ} {R : Finset kˣ} (hR : IsShellReps c a R) :
    (resCard k : ℂ) ^ (-(a : ℂ) / 2) *
      ∑ r ∈ R, ((((χ * absPow k ((-(1 / 2) : ℝ) : ℂ)) r)⁻¹ : ℂˣ) : ℂ) * (ψ (r : k) : ℂ) =
    (Real.sqrt (nabs k c) : ℂ) * ∑ r ∈ R, (((χ r)⁻¹ : ℂˣ) : ℂ) * (ψ (r : k) : ℂ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hq := q_pos (k := k)
  have h1 : (resCard k : ℝ) ^ (-(a : ℝ) / 2) * (nabs k r ^ (-(1 / 2) : ℝ))⁻¹ = Real.sqrt (nabs k c) := by
    rw [LGrp.nabs_eq_zpow, LGrp.nabs_eq_zpow, hR.1 r hr, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
      ← Real.rpow_intCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
    congr 1
    push_cast
    ring
  rw [← h1, MonoidHom.mul_apply, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val (absPow k _ r), val_absPow,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow hq.le, Complex.ofReal_cpow (nabs_pos' r).le]
  push_cast
  ring
end GlobalTheory.LocLanglands.MeasModel
