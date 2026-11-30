-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_int_near_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:40.447145+00:00
-- url     : https://prove2.me/submissions/5ff24c13-cdfd-4882-9479-9a40606c1bb1

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_c7.hex_0f.Thm_Formalism_MainNotions_LeviCoordinates_cn_hL_nonneg
import Theorems.hex_19.hex_82.Thm_Formalism_MainNotions_LeviCoordinates_cn_hL_measurable
import Theorems.hex_3e.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_cn_Psi_dens_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f7.hex_b8.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_log
import Theorems.hex_b7.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_cn_lint_prod
import Theorems.hex_c0.hex_e6.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurableSet_Reg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (n0 f n q : ℕ) (de ts : ℝ) (hn : n0 + 2 * ∑ x, j x = n)
    (hq : ∑ x, j x ≤ q) (hde : 0 ≤ de) (hsm : de * q * n * f ≤ 1 / 100) (h0 : 0 < ts) (h1 : ts ≤ 1 / 2) :
    ∫⁻ t in cn_Reg a, cn_Psi j n0 f de ts t * ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤
      2 * ENNReal.ofReal (∏ x, (2 * (f : ℝ) * j x * Real.log (1 / (2 * ts)))) := by
  have s1 : ∫⁻ t in cn_Reg a, cn_Psi j n0 f de ts t * ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤
      ∫⁻ t in cn_Reg a, 2 * ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) :=
    setLIntegral_mono' (cn_measurableSet_Reg a) fun t ht => cn_Psi_dens_le j n0 f n q de ts hn hq hde hsm ht
  have s2 : ∫⁻ t in cn_Reg a, 2 * ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) ≤
      ∫⁻ t : Fin a → ℝ, 2 * ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) := setLIntegral_le_lintegral _ _
  have hm : Measurable fun t : Fin a → ℝ => ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun x _ =>
      (cn_hL_measurable f (j x) ts).comp (measurable_pi_apply x))
  have s3 : ∫⁻ t : Fin a → ℝ, 2 * ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) =
      2 * ∫⁻ t : Fin a → ℝ, ENNReal.ofReal (∏ x, cn_hL f (j x) ts (t x)) := lintegral_const_mul _ hm
  have s4 := cn_lint_prod (fun x => cn_hL f (j x) ts) (fun x => (cn_int_log f (j x) ts h0 h1).1)
    (fun x s => cn_hL_nonneg f (j x) h0 s)
  have s5 : ∏ x, ∫ s, cn_hL f (j x) ts s = ∏ x, (2 * (f : ℝ) * j x * Real.log (1 / (2 * ts))) :=
    Finset.prod_congr rfl fun x _ => (cn_int_log f (j x) ts h0 h1).2
  rw [s5] at s4
  rw [s4] at s3
  exact s1.trans (s2.trans s3.le)
end Formalism.MainNotions.LeviCoordinates
