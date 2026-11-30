-- Prove2me | solution 1 for GlobalTheory.SatForm.scholzeWeinsteinB_of_subspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:17:58.233712+00:00
-- url     : https://prove2.me/submissions/c39e5c85-ac68-4642-b51e-df1d033e2e0f

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Theorems.hex_cf.hex_da.Thm_GlobalTheory_SatForm_exists_smul_eq_tmul
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_SatForm_baseChange_one_tmul_eq_zero_iff
import Theorems.hex_bb.hex_94.Thm_GlobalTheory_SatForm_baseChange_eq_zero_iff
import Theorems.hex_aa.hex_6d.Thm_GlobalTheory_SatForm_one_tmul_mem_span_iff
import Theorems.hex_a4.hex_f2.Thm_GlobalTheory_T_p_divisible_differentials_torsion_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm
namespace GlobalTheory.SatForm
theorem _root_.solution (hPD : GlobalTheory.Published.PrismaticDieudonneHodge)
    (hC : GlobalTheory.Published.PDivisibleGroupsOverOC) : GlobalTheory.Published.ScholzeWeinsteinB := by
  intro p _ C _ _ _ v O _ _ hv _ _ _
  haveI : IsDomain O := hv.hom_inj.isDomain _
  haveI : IsFractionRing O C := hv.isFractionRing
  have tf : ∀ G : GlobalTheory.PDivGroup p O, ∀ (c : O) (w : G.dual.omega), c ≠ 0 → c • w = 0 → w = 0 :=
    fun G => GlobalTheory.T.p_divisible_differentials_torsion_free hPD p C v O hv G.dual
  obtain ⟨h1, h2⟩ := hC p C v O hv
  refine ⟨fun G H f hf => h1 G H f ?_, fun h W hW => ?_⟩
  · intro x hx
    rw [GlobalTheory.Published.hodgeTateSubspace, LinearMap.mem_ker] at hx ⊢
    obtain ⟨s, m, hs, hsm⟩ := exists_smul_eq_tmul (C := C) x
    have hm : G.hodgeTateLinear m = 0 := (baseChange_eq_zero_iff _ (tf G) x hs hsm).1 hx
    refine (baseChange_eq_zero_iff (C := C) _ (tf H) _ hs ?_).2 (hf m hm)
    rw [← LinearMap.map_smul_of_tower, hsm, LinearMap.baseChange_tmul]
  · obtain ⟨G, e, he⟩ := h2 h (Submodule.span C (TensorProduct.mk O C _ 1 '' W))
    refine ⟨G, e, fun x => ?_⟩
    have hx := he ((1 : C) ⊗ₜ x)
    rw [GlobalTheory.Published.hodgeTateSubspace, LinearMap.mem_ker, baseChange_one_tmul_eq_zero_iff _ (tf G),
      LinearMap.baseChange_tmul, one_tmul_mem_span_iff W hW] at hx
    exact hx
end GlobalTheory.SatForm
