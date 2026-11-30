-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameAB.isInvTame_chiProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:47:22.86708+00:00
-- url     : https://prove2.me/submissions/cbf198e8-103f-4447-a0aa-0c804a330f8b

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Theorems.hex_95.hex_29.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_tmul
import Theorems.hex_78.hex_82.Thm_GlobalTheory_GeoActCompare_TameAB_finPart_cA
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_mem_intAE
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_GeoActCompare_TameAB_swapAE_mem
import Theorems.hex_65.hex_2e.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_idealHat
import Theorems.hex_2c.hex_da.Thm_GlobalTheory_GeoActCompare_TameAB_exists_unit_subring
import Theorems.hex_e1.hex_16.Thm_GlobalTheory_GeoActCompare_TameAB_resS_eq_of_cong
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_9c.hex_9d.Thm_GlobalTheory_GeoActCompare_chiProd_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameAB
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (hle : ∀ w : ↥Pg, l.Mb ≤ w.1.asIdeal) (K : Type) [Field K] (σ : K →+* ℂ) (μ : (AE D)ˣ →* Circle) (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ), LatticeBasisLifts.IsInvTame σ Pg μ χ → LevelLiftConditions.IsInvTame σ l.Mb (l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)) μ (chiProd hle χ) := by
  intro D H l Pg hle K _ σ μ χ h x hx u ub hub h1 h2
  obtain ⟨hinf, hi, hi'⟩ := hx
  obtain ⟨U, hU⟩ := exists_unit_subring ((swapAE D).comp (finPart D)) (LatticeBasisLifts.OAf D) x (swapAE_mem hi) (swapAE_mem hi')
  obtain ⟨Ub, hUb⟩ := exists_unit_subring ((swapAE D).comp ((cFin D).comp (finPart D))) (LatticeBasisLifts.OAf D) x
    (swapAE_mem (cFin_mem_intAE H hi)) (swapAE_mem (cFin_mem_intAE H hi'))
  have key := h x U Ub hinf hU (by rw [finPart_cA]; exact hUb)
  have e1 : ∀ w : ↥Pg, Units.map (Formalism.L2.DIV.resS D.host.F w.1).toMonoidHom U =
      Units.map (Ideal.Quotient.factor (hle w)).toMonoidHom ub := fun w => Units.ext (by
    have := resS_eq_of_cong w.1 (hle w) U _ hU u h1
    refine this.trans ?_
    change _ = Ideal.Quotient.factor (hle w) (ub : 𝓞 D.host.E ⧸ l.Mb)
    rw [hub]
    rfl)
  have e2 : ∀ w : ↥Pg, Units.map (Formalism.L2.DIV.resS D.host.F w.1).toMonoidHom Ub = 1 := fun w => Units.ext (by
    have h3 := cFin_idealHat H h2
    rw [RingHom.map_sub, cFin_tmul, ← H.bar_eq, map_one] at h3
    exact resS_eq_of_cong w.1 (hle w) Ub _ hUb 1 h3)
  rw [key, chiProd_apply, Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [e1, e2, map_one, Units.val_one, map_one, mul_one]
  exact mul_inv_cancel₀ ((map_ne_zero σ).2 (Units.ne_zero _))
end GlobalTheory.GeoActCompare.TameAB
