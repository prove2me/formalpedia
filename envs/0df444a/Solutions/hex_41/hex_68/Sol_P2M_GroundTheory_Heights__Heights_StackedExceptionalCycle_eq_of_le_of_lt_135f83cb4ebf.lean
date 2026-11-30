-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:48.067996+00:00
-- url     : https://prove2.me/submissions/9d6f23c2-1b86-444e-9172-abd2e1370540

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCycle
theorem _root_.solution {Γ W Q : Ideal A} [hΓ : Γ.IsPrime] {x : A} (hW : W ∈ (Γ ⊔ Ideal.span {x}).minimalPrimes)
    [hQ : Q.IsPrime] (hΓQ : Γ ≤ Q) (hQW : Q < W) : Q = Γ := by
  have hWp : W.IsPrime := hW.1.1
  let f := Ideal.Quotient.mk Γ
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hΓW : Γ ≤ W := hΓQ.trans hQW.le
  have hWf : (W.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (by rwa [Ideal.mk_ker])
  have hQf : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective hf (by rwa [Ideal.mk_ker])
  have h1 : (W.map f).height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hW
  have h_lt : Q.map f < W.map f := (Ideal.map_mono hQW.le).lt_of_not_ge fun e => hQW.not_ge (by
    simpa only [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, f, Ideal.mk_ker,
      sup_eq_left.mpr hΓQ, sup_eq_left.mpr hΓW] using Ideal.comap_mono (f := f) e)
  have : (W.map f).FiniteHeight := ⟨Or.inr (h1.trans_lt (WithTop.coe_lt_top 1)).ne⟩
  have h0 := (Ideal.height_strict_mono_of_isPrime_of_isPrime h_lt).trans_le h1
  rw [Order.lt_one_iff, Ideal.height_eq_zero_iff] at h0
  have hle : Q.map f ≤ ⊥ := h0.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le
  refine le_antisymm (fun y hy => ?_) hΓQ
  have hy0 : f y = 0 := (Submodule.mem_bot _).mp (hle (Ideal.mem_map_of_mem f hy))
  exact Ideal.Quotient.eq_zero_iff_mem.mp hy0
end GroundTheory.Heights₂.Heights.StackedExceptionalCycle
