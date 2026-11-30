-- Prove2me | solution 1 for PI.LocHerm.OProj.sqCase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:36.591236+00:00
-- url     : https://prove2.me/submissions/aa0824ef-e22f-46ff-a0d8-d216d808b229

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
import Theorems.hex_b7.hex_b3.Thm_PI_LocHerm_OProj_proj_of_two_idem
import Theorems.hex_5d.hex_3d.Thm_PI_LocHerm_OProj_exists_mul_idem
import Theorems.hex_c2.hex_29.Thm_PI_LocHerm_OProj_exists_idem
import Theorems.hex_69.hex_e6.Thm_PI_LocHerm_SlopeTestRemainingChoices_algebraMap_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.LocHerm.OProj
theorem _root_.solution : SqCase := by
  intro F _ _ _ E _ _ _ _ M hM θ hθ hc D hD0 hD hs
  obtain ⟨s, hs⟩ := hs
  intro W _ _ P hP
  have := hM.loc
  have := hM.char0
  obtain ⟨e, heO, hee, hcj⟩ := exists_idem M.L θ hc D hD s hs hD0
  let _ : Algebra 𝒪[F] M.L.O :=
    ((algebraMap 𝒪[F] E).codRestrict M.L.O
      (fun a => PI.LocHerm.SlopeTestRemainingChoices.algebraMap_mem_O M.L a)).toAlgebra
  have _ : Module.Finite M.L.O P := Module.Finite.iff_fg.mpr hP
  have h1O : 1 - e ∈ M.L.O := M.L.O.sub_mem M.L.O.one_mem heO
  have hcj' : M.L.cj (1 - e) = 1 - (1 - e) := by
    rw [map_sub, map_one, hcj]
  refine proj_of_two_idem 𝒪[F] (⟨e, heO⟩ : M.L.O) (Subtype.ext hee) ?_ ?_ ?_
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := exists_mul_idem M.L e heO hee hcj x hx
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := exists_mul_idem M.L (1 - e) h1O (by linear_combination hee) hcj' x hx
    exact ⟨a, Subtype.ext ha⟩
  · intro a q ha h
    have ha' : (a : F) ≠ 0 := fun h0 => ha (Subtype.ext h0)
    have h1 : algebraMap F E (a : F) • (q : W) = 0 := congrArg Subtype.val h
    apply Subtype.ext
    calc (q : W) = algebraMap F E ((a : F)⁻¹ * a) • (q : W) := by
          rw [inv_mul_cancel₀ ha', map_one, one_smul]
      _ = algebraMap F E (a : F)⁻¹ • (algebraMap F E (a : F) • (q : W)) := by
          rw [map_mul, mul_smul]
      _ = 0 := by rw [h1, smul_zero]
end PI.LocHerm.OProj
