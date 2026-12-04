-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Geo.piIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:51.804208+00:00
-- url     : https://prove2.me/submissions/7913de31-a1c8-4ed9-aca9-c0b37f8ee2ef

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_42.hex_fc.Thm_Formalism_L2_SG_Pf_IdBlocks2_TensIrr_tens_irr
import Theorems.hex_cb.hex_80.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_kset_unitary
import Theorems.hex_f7.hex_c5.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_uj_of_unitary
import Theorems.hex_99.hex_2a.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_sAt_mem
import Theorems.hex_13.hex_2f.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_matW_sAt_self
import Theorems.hex_c4.hex_a0.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_matW_sAt_ne
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_b5.hex_69.Thm_PI_MultFromLatWork_kset_unitary
import Theorems.hex_ac.hex_3b.Thm_PI_UnitaryGroupMassFormula_PhConvProj_SelfAdj_inner_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.IdBlocks2.UkEmb Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.IdBlocks2.Geo
theorem _root_.solution : Formalism.L2.SG.TermOp.IdBlocks.PiIrr X u := by
  have : ∀ v, Nontrivial (X.Vloc u v) := fun v => (X.piLoc_type u v).1
  intro S hS
  have hrep := X.piU_rep u
  refine tens_irr (X.tensU u) (X.tensU_inner u) (X.tensU_span u) ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)
    (fun s => (X.piU u s : X.Vpi u →ₗ[ℂ] X.Vpi u)) ?_ ?_
    (fun v => {a | ∃ g ∈ Formalism.REAL.Kset (allPos D.R.k), a = (X.piLoc u v g : X.Vloc u v →ₗ[ℂ] X.Vloc u v)})
    ?_ ?_ ?_ ?_ S hS
  · intro s hs p q
    exact hrep.2.2.1 s (hinf_le_sinf X u s hs) p q
  · intro s hs
    refine ⟨s⁻¹, (Hinf X u).inv_mem hs, fun w => ?_⟩
    show X.piU u s⁻¹ (X.piU u s w) = w
    rw [← ContinuousLinearMap.mul_apply, ← hrep.2.1 _ (hinf_le_sinf X u _ ((Hinf X u).inv_mem hs)) _
      (hinf_le_sinf X u s hs), inv_mul_cancel, hrep.1]
    rfl
  · rintro v a ⟨g, hg, rfl⟩ p q
    have hn := (X.piLoc_type u v).2.2.1.2.1 g (uj_of_unitary (kset_unitary hg).1)
    let L : X.Vloc u v →ₗᵢ[ℂ] X.Vloc u v := ⟨(X.piLoc u v g : X.Vloc u v →ₗ[ℂ] X.Vloc u v), hn⟩
    exact L.inner_map_map p q
  · rintro v a ⟨g, hg, rfl⟩ y
    have hu := kset_unitary hg
    refine ⟨X.piLoc u v gᴴ y, ?_⟩
    have hmul := (X.piLoc_type u v).2.2.1.1.2 g (uj_of_unitary hu.1) gᴴ
      (uj_of_unitary (by rw [Matrix.conjTranspose_conjTranspose]; exact hu.2))
    show X.piLoc u v g (X.piLoc u v gᴴ y) = y
    rw [← ContinuousLinearMap.comp_apply, ← hmul, hu.2, (X.piLoc_type u v).2.2.1.1.1]
    rfl
  · intro v S' hS'
    have := (X.piLoc_type u v).2.2.2.2.2.1 S' le_top (fun g hg x hx => hS' _ ⟨g, hg, rfl⟩ x hx)
    exact this
  · rintro v a ⟨g, hg, rfl⟩
    have hu := kset_unitary hg
    refine ⟨sAt X u v g hu.1, sAt_mem X u v g hu.1, fun x => ?_⟩
    show X.piU u (sAt X u v g hu.1) (X.tensU u x) = _
    rw [X.tensU_equiv u _ (sAt_mem X u v g hu.1) x]
    congr 1
    funext w
    by_cases hw : w = v
    · subst hw
      rw [matW_sAt_self, Function.update_self]
      rfl
    · rw [matW_sAt_ne X u v w hw, Function.update_of_ne hw, (X.piLoc_type u w).2.2.1.1.1]
      rfl
end Formalism.L2.SG.Pf.IdBlocks2.Geo
