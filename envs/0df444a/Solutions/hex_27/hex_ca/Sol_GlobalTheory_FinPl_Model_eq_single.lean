-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.eq_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:11:15.006375+00:00
-- url     : https://prove2.me/submissions/8086d187-a766-4335-9eb1-e07790789e00

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_Supp_adTens_ext
import Theorems.hex_79.hex_86.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_ne
import Theorems.hex_29.hex_28.Thm_GlobalTheory_AdelicU_Supp_compFin_singleTens_self
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_AdelicU_Supp_compInf_singleTens
import Theorems.hex_5c.hex_d1.Thm_GlobalTheory_AdelicU_Supp_tens_map_map
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.Supp.compFin_singleTens_self
attribute [local simp] GlobalTheory.AdelicU.Supp.compInf_singleTens



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution {v : Pl D} {a : AE D} (ha : a ∈ idAt D (· = v)) : a = singleTens D.host.E v (compAt D v a) := by
  have hc : ∀ u (z : AE D), GlobalTheory.AdelicU.compFin D.host.F D.host.E u z = compAt D u z := fun u z =>
    (tens_map_map (sndA D.host.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F u) z).symm
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 ha
  refine adTens_ext (fun w => ?_) fun u => ?_
  · rw [compInf_singleTens]
    refine (tens_map_map (fstA D.host.F) (GlobalTheory.AutFunCompare.evW w) a).symm.trans ?_
    exact (congrArg (Algebra.TensorProduct.map (GlobalTheory.AutFunCompare.evW w) (AlgHom.id D.host.F D.host.E)) h1).trans (map_zero _)
  · by_cases e : u = v
    · subst e; rw [compFin_singleTens_self, hc]
    · rw [compFin_singleTens_ne e, hc]
      exact (Submodule.mem_iInf _).1 h2 ⟨u, e⟩
end GlobalTheory.FinPl.Model
