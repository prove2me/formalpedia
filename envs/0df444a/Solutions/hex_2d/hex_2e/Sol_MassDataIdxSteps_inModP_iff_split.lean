-- Prove2me | solution 1 for MassDataIdxSteps.inModP_iff_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:38:11.226405+00:00
-- url     : https://prove2.me/submissions/0210a84d-0b7d-4208-8107-ed3a87a8d564

import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Theorems.hex_2f.hex_22.Thm_MassDataIdxSteps_imA_OEp_one
import Theorems.hex_84.hex_38.Thm_MassDataIdxSteps_imA_OEp_sub
import Theorems.hex_c3.hex_c5.Thm_MassDataIdxSteps_imA_eps_mem
import Theorems.hex_e8.hex_60.Thm_MassDataIdxSteps_inModP_smul
import Theorems.hex_54.hex_b6.Thm_MassDataIdxSteps_inModP_of_inModP_smul_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) (m : ℕ) (S : Set (Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E))
    (y : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E) :
    InModP X p m S y ↔ InModP X p m ((fun s => epsP X p • s) '' S) (epsP X p • y) ∧
      InModP X p m ((fun s => (1 - epsP X p) • s) '' S) ((1 - epsP X p) • y) := by
  have h1 : (1 - epsP X p) ∈ OEp X p := imA_OEp_sub X p (imA_OEp_one X p) (imA_eps_mem X p)
  constructor
  · intro h
    exact ⟨inModP_smul X p m S (imA_eps_mem X p) h, inModP_smul X p m S h1 h⟩
  · rintro ⟨h₁, h₂⟩
    have e1 := inModP_of_inModP_smul_image X p m S (imA_eps_mem X p) h₁
    have e2 := inModP_of_inModP_smul_image X p m S h1 h₂
    have hy : epsP X p • y + (1 - epsP X p) • y = y := by
      rw [sub_smul, one_smul]
      abel
    rw [← hy]
    unfold InModP at e1 e2 ⊢
    exact add_mem e1 e2
end MassDataIdxSteps
