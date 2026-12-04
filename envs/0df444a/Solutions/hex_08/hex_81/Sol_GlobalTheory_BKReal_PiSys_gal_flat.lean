-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.gal_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:46.792884+00:00
-- url     : https://prove2.me/submissions/afa08e2a-e072-469d-b211-239e3dba8c46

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
import Theorems.hex_ae.hex_2b.Thm_AdicCoeffGalois_Bridge_AdicMaps_coeff_galois
import Theorems.hex_ce.hex_85.Thm_GlobalTheory_AdicMaps_coeff_galois
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94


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
open GlobalTheory.BKReal.PiSys
variable {l e} (ϖ : PiSys l e)
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution (g : GQ l) : Per.σF g ϖ.flat = ϖ.kummer g * ϖ.flat :=
  Perfection.ext fun n => by
    refine (GlobalTheory.AdicMaps.coeff_galois l g ϖ.flat n (ϖ.seqO n) rfl).trans ?_
    change Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (Per.σO g (ϖ.seqO n)) =
      Ideal.Quotient.mk _ (ϖ.ratio g n) * Ideal.Quotient.mk _ (ϖ.seqO n)
    rw [← map_mul]
    congr 1
    refine Subtype.ext (((GlobalTheory.RingIface.sigO_coe l g (ϖ.seqO n)).trans (GlobalTheory.RingBasics.σC_coe g (ϖ.seq n))).trans ?_)
    rw [MulMemClass.coe_mul, coe_ratio, coe_seqO, ← map_mul, div_mul_cancel₀ _ (ϖ.seq_ne_zero n)]
    rfl
end GlobalTheory.BKReal.PiSys
