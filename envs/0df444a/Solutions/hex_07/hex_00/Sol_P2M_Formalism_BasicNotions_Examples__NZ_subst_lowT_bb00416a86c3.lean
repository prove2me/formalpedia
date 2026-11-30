-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_subst_lowT_bb00416a86c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:00:16.873661+00:00
-- url     : https://prove2.me/submissions/5f842f5d-a361-4ed5-b8fb-aabec4c59bc0

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_42.hex_1a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_prodF_22f5f6844327
import Theorems.hex_9d.hex_fd.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_pow_21cb3bec1dd9
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_e9.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_lowT_af9c5566d8d4
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_10.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006
import Theorems.hex_0f.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowAct_hw_ed98cf931f05


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (b : Kf) (hb : b ≠ 0) (A : ∀ v, Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v)) (hA : ∀ v, LowT (A v))
    (hd : ∀ v s a, IsZPow b (P.gPos v s (A v) a a)) :
    ∃ c : Kf, IsZPow b c ∧ P.subst (fun v s => P.gPos v s (A v)) (EV P) = c • EV P := by
  unfold EV
  rw [subst_prodF]
  simp_rw [rowAct_hw Kf le_rfl _ _ (gPos_lowT P _ _ _ (hA _))]
  refine ⟨_, ?_, prodF_smul P _ _⟩
  refine IsZPow.prod hb _ _ fun v _ => IsZPow.prod hb _ _ fun s _ => ?_
  unfold hwScal
  exact IsZPow.prod hb _ _ fun t _ => (IsZPow.prod hb _ _ fun a _ => hd v s _).pow _
end Formalism.BasicNotions.Examples₂.NZ
