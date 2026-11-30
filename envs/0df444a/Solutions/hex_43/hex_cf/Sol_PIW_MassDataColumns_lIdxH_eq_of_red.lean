-- Prove2me | solution 1 for PIW.MassDataColumns.lIdxH_eq_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:20.254809+00:00
-- url     : https://prove2.me/submissions/e77a7e2f-d713-4b03-89f7-ccb6276db473

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Theorems.hex_6f.hex_66.Thm_P2M_PIW_MassDataColumns_gOf_prime__419994d6e3c8
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
    (ρ : KvH X u p.1 →* GL (Fin D.R.k) (ZMod (gOf p))) (hs : Function.Surjective ρ)
    (hk : ρ.ker ≤ (unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1))
    (hc : Nat.card (((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ) = ukC D.R.k (gOf p)) :
    (lIdxH X hb u p : ℝ) = (glkC D.R.k (gOf p) : ℝ) / (ukC D.R.k (gOf p) : ℝ) := by
  classical
  haveI : Fact (gOf p).Prime := ⟨gOf_prime' X p⟩
  haveI : NeZero (gOf p) := ⟨(gOf_prime' X p).ne_zero⟩
  have hidx : (((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ).index = lIdxH X hb u p :=
    Subgroup.index_map_eq _ hs hk
  have hmul := Subgroup.card_mul_index (((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ)
  have hpos : 0 < Nat.card (((unitaryLevelLocalComponent X hb u p.1).subgroupOf (KvH X u p.1)).map ρ) := Nat.card_pos
  rw [hidx, hc] at hmul
  rw [hc] at hpos
  have hgl : Nat.card (GL (Fin D.R.k) (ZMod (gOf p))) = glkC D.R.k (gOf p) := by
    unfold glkC
    first
      | rfl
      | (rw [Matrix.card_GL_field, ZMod.card]; done)
      | done
  rw [hgl] at hmul
  rw [eq_div_iff (by exact_mod_cast hpos.ne'), ← hmul]
  push_cast
  ring
end PIW.MassDataColumns
