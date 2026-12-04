-- Prove2me | solution 1 for GlobalTheory.VacCyclic.mem_span_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:17:45.533029+00:00
-- url     : https://prove2.me/submissions/9b771e86-00cd-42c7-a7bc-4f8024cf5171

import Mathlib
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_8d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMemSpanHeisenbergTranslatesOfNeZero
import Theorems.hex_11.hex_21.Thm_GlobalTheory_VacCyclic_exists_mem_of_eigen
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_VacCyclic_fin_add
import Theorems.hex_f1.hex_52.Thm_GlobalTheory_VacCyclic_fin_neg
import Theorems.hex_e4.hex_cb.Thm_GlobalTheory_VacCyclic_fin_zero
import Theorems.hex_71.hex_ae.Thm_GlobalTheory_VacCyclic_psi_diff
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_VacCyclic_prop_of_eigen
import Theorems.hex_eb.hex_cd.Thm_GlobalTheory_VacCyclic_heis_mem_span
import Theorems.hex_82.hex_53.Thm_GlobalTheory_VacCyclic_mem_of_heis_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacCyclic
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.VacCyclic
theorem _root_.solution (Λ : AddSubgroup (WO S T)) (hfin : ∀ u ∈ Λ, u.map (infPart D) = 0)
    (hdual : ∀ u : WO S T, u.map (infPart D) = 0 → (∀ u' ∈ Λ, ψ (symplO S T u u') = 1) → u ∈ Λ) {f₀ f : WO S T → ℂ}
    (hε : ∀ u : Λ, ∃ ε : ℂ, ε ≠ 0 ∧ heisO ψ S T u f₀ = ε • f₀)
    (hf : f ∈ Submodule.span ℂ (Set.range fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f₀))
    (hf0 : f ≠ 0) :
    f₀ ∈ Submodule.span ℂ (Set.range fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f) := by
  choose ε hε0 hε using hε
  have hfW : f ∈ Submodule.span ℂ (Set.range fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f) :=
    Submodule.subset_span ⟨⟨0, fin_zero⟩, GlobalTheory.LatVac.heisO_zero ψ f⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  have hfs : f ∈ Submodule.span ℂ ((fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f₀) '' c.support) := by
    rw [← hc]
    exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  obtain ⟨a, ha⟩ := exists_mem_of_eigen (fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f₀)
    (fun u : Λ => GlobalTheory.SplitScalar.heisL ψ S T u) (fun a u => ψ (symplO S T u a) * ε u)
    (fun a u => by
      rw [GlobalTheory.SplitScalar.heisL_apply, GlobalTheory.SplitScalar.heisO_comm, hε, GlobalTheory.LatVac.heisO_smul, smul_smul])
    (fun a b h => prop_of_eigen (hε ⟨_, hdual _ (fin_add (fin_neg b.2) a.2) fun u hu =>
      psi_diff (mul_right_cancel₀ (hε0 ⟨u, hu⟩) (h ⟨u, hu⟩))⟩))
    _ (fun u x hx => by
      rw [GlobalTheory.SplitScalar.heisL_apply]
      exact heis_mem_span (hfin u u.2) hx) c.support f hfs hfW hf0
  exact mem_of_heis_mem (heis_mem_span (fin_neg a.2) ha)
end GlobalTheory.VacCyclic
