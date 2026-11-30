-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:41:05.963093+00:00
-- url     : https://prove2.me/submissions/95899db8-68ad-490c-87f1-012c0e61992b

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Theorems.hex_58.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gOf_spec_4388913bbb95
import Theorems.hex_51.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
import Theorems.hex_83.hex_15.Thm_Formalism_MainNotions_G_Inhab_isLatTup_smul_iff
import Theorems.hex_45.hex_d7.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_mul
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul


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
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (γ : (levB P hp).Γ) (L : P.Tup) :
    valE P hp ((levB P hp).smul γ L) = ((levB P hp).χ γ : O) • (levB P hp).actX γ (valE P hp L) := by
  classical
  unfold valE
  by_cases hL : P.IsLatTup L
  · have hL' : P.IsLatTup ((levB P hp).smul γ L) := (Formalism.MainNotions.G.Inhab.isLatTup_smul_iff P (levB P hp) γ L).mpr hL
    rw [dif_pos hL', dif_pos hL]
    rw [wd P hp v0 (gOf P hp _ hL') (γ * gOf P hp L hL) (by rw [gOf_spec, jd_smul_mul, gOf_spec])]
    rw [map_mul, Units.val_mul, jd_actX_mul, LinearMap.comp_apply, mul_smul, LinearMap.map_smul_of_tower]
  · have hL' : ¬ P.IsLatTup ((levB P hp).smul γ L) := fun h =>
      hL ((Formalism.MainNotions.G.Inhab.isLatTup_smul_iff P (levB P hp) γ L).mp h)
    rw [dif_neg hL', dif_neg hL, map_zero, smul_zero]
end Formalism.BasicNotions.Examples₂.NZ
