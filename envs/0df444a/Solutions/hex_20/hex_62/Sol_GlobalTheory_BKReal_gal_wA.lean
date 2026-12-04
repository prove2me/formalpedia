-- Prove2me | solution 1 for GlobalTheory.BKReal.gal_wA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:01.237205+00:00
-- url     : https://prove2.me/submissions/6a0cca84-4714-45b4-999d-f3a5a434ae48

import Mathlib
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_ae.hex_2b.Thm_AdicCoeffGalois_Bridge_AdicMaps_coeff_galois
import Theorems.hex_ce.hex_85.Thm_GlobalTheory_AdicMaps_coeff_galois
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_RingIface_sigA_coeff
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
import Theorems.hex_36.hex_65.Thm_GlobalTheory_UnramIdem_tilt_pow
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_8a.hex_9c.Thm_SigmaCoeffA_Bridge_sigA_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ)
variable [NeZero a]
variable (e : ℕ) [NeZero e]
namespace GlobalTheory.BKReal
theorem _root_.solution {g : GQ l} (hg : ∀ x ∈ Kunr l a, g x = x) (w : Wq l a) : Per.σA g (wA l a w) = wA l a w := by
  obtain ⟨z, ω, hω, hz, h⟩ := exists_gen l a
  have h1 := one_lt_pow_l l a
  have hω' : g ω = ω := hg ω (IntermediateField.subset_adjoin _ _ (show ω ^ l ^ a = ω by
    rw [← Nat.sub_add_cancel h1.le, pow_succ, hω.pow_eq_one, one_mul]))
  have hd : ¬ l ∣ l ^ a - 1 := fun h => hl.out.not_dvd_one
    ((Nat.dvd_sub_iff_right h1.le (dvd_pow_self l (NeZero.ne a))).1 h)
  have h2 : Per.σF g (Fq.val l a z) = Fq.val l a z := by
    refine (GlobalTheory.UnramIdem.tilt_pow (k := 1) hd dvd_rfl hz fun n => ?_).trans (pow_one _)
    obtain ⟨y, y1, y2, y3⟩ := hz n
    refine ⟨Per.σO g y, ?_, by rw [← map_pow, y2, map_one],
      GlobalTheory.AdicMaps.coeff_galois l g _ n y y3⟩
    rw [GlobalTheory.RingIface.sigO_coe l g y, ← map_pow, y1, GlobalTheory.RingBasics.σC_coe, hω', pow_one]
  refine WittVector.ext fun n => ?_
  refine (GlobalTheory.RingIface.sigA_coeff l g _ n).trans ?_
  change Per.σF g (Fq.val l a (w.coeff n)) = Fq.val l a (w.coeff n)
  rcases eq_or_ne (w.coeff n) 0 with h0 | h0
  · rw [h0, map_zero, map_zero]
  · obtain ⟨k, hk⟩ := h _ h0
    rw [hk, map_pow, map_pow, h2]
end GlobalTheory.BKReal
