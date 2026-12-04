-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.lk_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:38:54.66056+00:00
-- url     : https://prove2.me/submissions/67ed1744-9ba5-4094-8452-2197e6a174e3

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_59.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnLatKer
import Theorems.hex_2f.hex_e9.Thm_PI_UnitaryGroupMassFormula_IAT_cls_tLd
import Theorems.hex_09.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mem_locP
import Theorems.hex_cb.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_unr_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open NumberField Ideal IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 1000000
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (A : AtTTied u) (K : ClsTied u i hi) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Lk A i hi v c) = Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (clsCrd D u i hi c) := by
  apply le_antisymm
  · obtain ⟨s, hs, h⟩ := unr_smul A v
    intro x hx
    obtain ⟨r, hr, hrx⟩ := (rlv_mem_locP _ _ _).1 hx
    obtain ⟨l, hl, m, hm, ex⟩ := Submodule.mem_sup.1 hrx
    obtain ⟨y, hy, ey⟩ := h (Ld D u i hi c) m hm
    refine (rlv_mem_locP _ _ _).2 ⟨s * r, fun h' => (Ideal.IsPrime.mem_or_mem inferInstance h').elim hs hr, ?_⟩
    rw [mul_smul, ← ex, smul_add, ey]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hl) (cls_tLd K c y hy)
  · intro x hx
    obtain ⟨r, hr, hrx⟩ := (rlv_mem_locP _ _ _).1 hx
    exact (rlv_mem_locP _ _ _).2 ⟨r, hr, Submodule.mem_sup_left hrx⟩
end PI.UnitaryGroupMassFormula.IAT
