-- Prove2me | solution 1 for Formalism.IndefR.Eqv.redFn_yOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:26.883697+00:00
-- url     : https://prove2.me/submissions/0a03d869-7dd6-43bd-b4e8-6d495f337e8f

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Theorems.hex_69.hex_21.Thm_Formalism_IndefR_Eqv_frGL_yOf
import Theorems.hex_76.hex_21.Thm_Formalism_IndefR_Eqv_ent_eq
import Theorems.hex_ab.hex_bb.Thm_Formalism_IndefR_Eqv_map_res_one
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) (hgi : Stabs Λ g⁻¹)
    (M : ℕ) (hM : ∀ j, ∃ z ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)),
      (g.val - 1) *ᵥ (fun i => β.val i j) = (M : Lev.EAf D) • z) (PP : Formalism.L2.DIV.Pl D.host.E)
    (hP : ((M : 𝓞 D.host.E)) ∈ PP.asIdeal) : Formalism.L2.DIV.redFn β PP g = 1 := by
  choose z hz hgz using hM
  have hs : ∀ i j, ((β⁻¹).val *ᵥ z j) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := fun i j => (frame_mem hF (z j)).mp (hz j) i
  let S : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E) := Matrix.of fun i j => ⟨_, hs i j⟩
  have hY : (yOf hF g hg hgi).val = 1 + M • S := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
    exact ent_eq hF g hg hgi M j (z j) (hgz j) i (hs i j)
  have e1 : Formalism.L2.DIV.redFn β PP g = Formalism.UG.bc (Formalism.L2.DIV.resS D.host.F PP) (yOf hF g hg hgi) := by
    conv_lhs => rw [← frGL_yOf hF g hg hgi]
    exact Formalism.L2.DIV.redFn_frGL β PP _
  rw [e1]
  apply Units.ext
  have e2 : ((Formalism.UG.bc (Formalism.L2.DIV.resS D.host.F PP) (yOf hF g hg hgi) : GL (Fin V.rank) (Formalism.L2.DIV.kP PP)) :
      Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.DIV.kP PP)) =
      (RingHom.mapMatrix (Formalism.L2.DIV.resS D.host.F PP)) (yOf hF g hg hgi).val := rfl
  rw [e2, hY, map_res_one PP M hP S, Units.val_one]
end Formalism.IndefR.Eqv
