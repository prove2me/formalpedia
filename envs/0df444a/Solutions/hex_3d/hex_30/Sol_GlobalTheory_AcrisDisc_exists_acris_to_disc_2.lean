-- Prove2me | solution 2 for GlobalTheory.AcrisDisc.exists_acris_to_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:26.66062+00:00
-- url     : https://prove2.me/submissions/da8a7486-8488-4326-aef7-63a9a6f044d1

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
import Theorems.hex_5e.hex_f6.Thm_GlobalTheory_AcrisDisc_UnitBall_isAdicComplete_unitBall
import Theorems.hex_1f.hex_8b.Thm_GlobalTheory_AcrisDisc_isAdicComplete_unitBall
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AcrisDisc_locMap_alg
import Theorems.hex_e1.hex_26.Thm_GlobalTheory_AcrisDisc_norm_locMap_acris0
import Theorems.hex_f9.hex_e5.Thm_CrisCompletionExists_Bridge_AdicMaps_exists_acris_completion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_28.hex_6a.Thm_GlobalTheory_AdicMaps_exists_acris_completion
import Theorems.hex_de.hex_c7.Thm_GlobalTheory_AdicMaps_padicMap_alg
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_28.hex_3e.Thm_GlobalTheory_T_breuilKisin_seedDisc_norm_bounds
import Theorems.hex_8a.hex_b5.Thm_PadicMapAlgebra_Bridge_AdicMaps_padicMap_alg
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
namespace GlobalTheory.AcrisDisc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K),
    ∃ γ : Per.Acris l →+* bk.DA bk.ρ₀,
      (∀ a : Ainf l, γ (algebraMap (Ainf l) (Per.Acris l) a) = bk.iA a) ∧ ∀ x, ‖γ x‖ ≤ 1 := by
  intro l _ K bk
  obtain ⟨-, hL, hθ⟩ := GlobalTheory.T.breuilKisin_seedDisc_norm_bounds l K bk
  let B := unitBall l (bk.ev X) bk.ρ₀
  haveI : IsAdicComplete (Ideal.span {(l : B)}) B := isAdicComplete_unitBall hL
  let f0 : Per.Acris0 l →+* B :=
    ((locMap bk).comp (Per.Acris0 l).val.toRingHom).codRestrict B
      (fun y => norm_locMap_acris0 hL hθ y y.2)
  have hbij : Function.Bijective (algebraMap B (GlobalTheory.AdicMaps.PHat l B)) := by
    have : ⇑(algebraMap B (GlobalTheory.AdicMaps.PHat l B)) = ⇑(AdicCompletion.of (Ideal.span {(l : B)}) B) := by
      funext b; rw [AdicCompletion.algebraMap_apply]; rfl
    rw [this]; exact AdicCompletion.of_bijective _ _
  let e := RingEquiv.ofBijective (algebraMap B (GlobalTheory.AdicMaps.PHat l B)) hbij
  obtain ⟨c, hc⟩ := GlobalTheory.AdicMaps.exists_acris_completion l
  let γ : Per.Acris l →+* bk.DA bk.ρ₀ :=
    B.subtype.comp (e.symm.toRingHom.comp ((GlobalTheory.AdicMaps.padicMap l f0).comp c.toRingHom))
  refine ⟨γ, fun a => ?_, fun x => (e.symm (GlobalTheory.AdicMaps.padicMap l f0 (c x))).2⟩
  have h1 : GlobalTheory.AdicMaps.padicMap l f0 (c (algebraMap (Ainf l) (Per.Acris l) a)) =
      algebraMap B (GlobalTheory.AdicMaps.PHat l B) (f0 (algebraMap (Ainf l) (Per.Acris0 l) a)) := by
    rw [GlobalTheory.RingIface.tower, hc]
    exact GlobalTheory.AdicMaps.padicMap_alg l f0 _
  show ((e.symm (GlobalTheory.AdicMaps.padicMap l f0 (c (algebraMap (Ainf l) (Per.Acris l) a))) : B) : bk.DA bk.ρ₀) = bk.iA a
  rw [h1]
  have h2 : e.symm (algebraMap B (GlobalTheory.AdicMaps.PHat l B) (f0 (algebraMap (Ainf l) (Per.Acris0 l) a))) =
      f0 (algebraMap (Ainf l) (Per.Acris0 l) a) := e.symm_apply_apply _
  rw [h2]
  exact locMap_alg bk a
end GlobalTheory.AcrisDisc
