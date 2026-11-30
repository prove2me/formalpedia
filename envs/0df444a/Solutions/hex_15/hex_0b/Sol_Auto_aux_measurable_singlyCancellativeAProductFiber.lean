-- Prove2me | solution 1 for Auto.aux_measurable_singlyCancellativeAProductFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:10:39.22416+00:00
-- url     : https://prove2.me/submissions/a1265f99-7f18-4935-a988-0361d64118e9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_90.hex_d3.Thm_Auto_aux_continuous_prismPoint_parameterized

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (fun q : aux_singlyCancellativeCSPairingSpace n k × ℝ =>
      aux_singlyCancellativeAProduct n k hk hkn F q.1.1 q.2 q.1.2.2) := by
  unfold aux_singlyCancellativeAProduct
  apply Finset.measurable_fun_prod Finset.univ
  intro h _
  apply Finset.measurable_fun_prod Finset.univ
  intro i _
  have hfiber : Continuous (fun q : aux_singlyCancellativeCSPairingSpace n k × ℝ =>
      (Fin.cons q.2 q.1.2.2 : RealVector (n - k + 1))) := by
    apply continuous_pi
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa using (continuous_snd : Continuous (fun q :
        aux_singlyCancellativeCSPairingSpace n k × ℝ => q.2))
    · exact (continuous_apply b).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hargs : Continuous (fun q : aux_singlyCancellativeCSPairingSpace n k × ℝ =>
      (q.1.1, (Fin.cons q.2 q.1.2.2 : RealVector (n - k + 1)))) :=
    (continuous_fst.comp continuous_fst).prodMk hfiber
  exact (F (prismIndex hk hkn i.succ)).continuous.measurable.comp
    ((aux_continuous_prismPoint_parameterized n k hk hkn h i.succ).comp hargs).measurable
end Auto
