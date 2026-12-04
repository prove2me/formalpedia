-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.t_notin_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:38:54.658486+00:00
-- url     : https://prove2.me/submissions/170624cd-6a26-4e6d-978c-076b80f826f9

import Definitions.hex_e8.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatSupSpan
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_3f.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TNotinSq
import Theorems.hex_67.hex_79.Thm_CrossDiaZero_dnk_tld
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) :
    (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) ∉ T.atT.Pv v ^ 2 := by
  intro hT
  obtain ⟨x0, hx0⟩ : ∃ x0, (D.fm u).fv 0 v c x0 ≠ 0 := by
    by_contra h
    apply (D.fm u).fv_ne 0 v c
    ext x0
    by_contra hx
    exact h ⟨x0, by rwa [LinearMap.zero_apply] at hx⟩
  obtain ⟨z, hz⟩ := T.lv0.pr_surj v c (((D.fm u).fv 0 v c x0)⁻¹ • x0)
  have hx : (D.fm u).fv 0 v c (T.lv0.pr v c z) = 1 := by
    rw [hz, map_smul, smul_eq_mul, inv_mul_cancel₀ hx0]
  have hTz : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • z.1 ∈ Lk T.atT 0 (Nat.zero_le _) v c :=
    Submodule.mem_sup_left (CrossDiaZero.dnk_tld T c z.1 z.2)
  have hte := T.lv0.te v c z hx hTz
  have hsq : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • z.1 ∈ T.atT.Pv v • Lk T.atT 0 (Nat.zero_le _) v c := by
    have h1 : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • z.1 ∈ (T.atT.Pv v ^ 2) • Ld D u 0 (Nat.zero_le _) c :=
      Submodule.smul_mem_smul hT z.2
    rw [pow_two, Submodule.mul_smul] at h1
    exact Submodule.smul_mono le_rfl le_sup_right h1
  have h0 := (T.lv0.prk_ker v c ⟨_, hTz⟩).2 hsq
  rw [hte] at h0
  exact (D.fm u).te_ne 0 v c h0
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
