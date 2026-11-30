-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:50.444618+00:00
-- url     : https://prove2.me/submissions/dedd5526-362b-4ed7-852b-ae0a9626c7c1

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_e2.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_torM_inv_b1d5144cefa8
import Theorems.hex_82.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_diagonal_d740064266a8
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_2c.hex_b7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_zpow_c03c006a31a8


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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v0 a0) : ∃ c : Kf, IsZPow 2 c ∧ P.natAct (torM P v0 a0) = c • (P.subst (Gtor P v0 a0)).toLinearMap := by
  refine ⟨∏ v, ∏ s : Fin (P.n' v), (P.gPos v s (torM P v0 a0 v : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))).det ^
      (-(lamAt (P.lam0 v) s (Fin.last P.m))), IsZPow.prod two_ne_zero _ _ fun v _ => IsZPow.prod two_ne_zero _ _ fun s _ => ?_, ?_⟩
  · refine IsZPow.zpow ?_ _
    show IsZPow 2 (P.gPos v s (Matrix.diagonal (dT P v0 a0 v))).det
    rw [gPos_diagonal, Matrix.det_diagonal]
    refine IsZPow.prod two_ne_zero _ _ fun a _ => ?_
    unfold dT; split_ifs
    · exact ⟨1, by rw [zpow_one, map_ofNat, map_ofNat]⟩
    · exact ⟨0, by rw [zpow_zero, map_one, map_one]⟩
  · unfold Places.natAct
    congr 2
    congr 1
    funext v s
    rw [torM_inv, gPos_diagonal]
    unfold Gtor dT
    congr 1; funext a
    split_ifs
    · rw [map_inv₀, map_inv₀, map_ofNat, map_ofNat]
    · rw [inv_one, map_one, map_one]
end Formalism.BasicNotions.Examples₂.NZ
