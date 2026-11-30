-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocDensCorank.cls_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:56:51.922754+00:00
-- url     : https://prove2.me/submissions/8ae5b08a-54d1-41a7-8e64-95ec156ea9f1

import Mathlib
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
import Theorems.hex_ab.hex_79.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_act_map
import Theorems.hex_92.hex_d1.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_prim_act
import Theorems.hex_0b.hex_b3.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_gram_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.UnitaryGroupMassFormula.LocDensCorank
theorem _root_.solution (H : Loc.HermSp M V) (ϖ : 𝒪[F]) (Λ : Submodule M.L.O V) {ι : Type} [Fintype ι]
    [DecidableEq ι] (P B : Matrix ι ι M.L.O) (hPB : P * B = 1) (hBP : B * P = 1) (G : Matrix ι ι E) :
    act P '' cls H ϖ Λ G ⊆
      cls H ϖ Λ (((P.map M.L.O.subtype).map M.L.cj).transpose * G * P.map M.L.O.subtype) := by
  rintro _ ⟨_, ⟨⟨w, hw1, hw2⟩, rfl⟩, rfl⟩
  refine ⟨⟨act P w, prim_act H Λ P B hPB hBP hw1, gram_act H _ P G hw2⟩, ?_⟩
  exact act_map (Submodule.mkQ _) P w
end PI.UnitaryGroupMassFormula.LocDensCorank
