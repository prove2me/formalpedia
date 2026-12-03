-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.tensLocX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:51.865482+00:00
-- url     : https://prove2.me/submissions/28f97eba-605a-4219-ad9a-742f74d04ee4

import Definitions.hex_69.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermT
import Definitions.hex_08.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_TcoordBound
import Theorems.hex_95.hex_ce.Thm_PI_UnitaryGroupMassFormula_UJClassMass_HX_tensInt_le
import Theorems.hex_dc.hex_1d.Thm_PI_UnitaryGroupMassFormula_UJClassMass_HX_tcoord_bound
import Theorems.hex_63.hex_b7.Thm_PI_UnitaryGroupMassFormula_UJClassMass_HX_coordBound
import Theorems.hex_fd.hex_10.Thm_PI_UnitaryGroupMassFormula_UJClassMass_HX_basisInt
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_4c.Thm_PI_UnitaryGroupMassFormula_UJClassMass_tcoord_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
open HX
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem _root_.solution (hI : LocInt) : TensLoc := by
  intro F E _ _ _ _ _
  classical
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let B := Module.finBasis F E
  obtain ⟨m, hm0, hm⟩ := coordBound B
  obtain ⟨n, hn0, hn⟩ := basisInt B
  refine ⟨((m * n : ℤ) : 𝓞 F), Int.cast_ne_zero.2 (mul_ne_zero hm0 hn0), ?_⟩
  rintro t e c ⟨s, hs, hse⟩
  have hsA := tensInt_le t hs
  have hk : ∀ k, ∃ d ∈ t.asIdeal.primeCompl, ∃ a : 𝓞 F,
      ((m : F) * B.coord k e) * (d : F) = (c : F) * (a : F) := by
    intro k
    obtain ⟨u, hu, hue⟩ := tcoord_bound B m hm t c k hsA
    rw [← hse] at hue
    have h2 : tcoord B k (t.adicCompletion F)
        (PI.UnitaryApproxDefs.inclE (F := F) (t.adicCompletion F) e) =
          algebraMap F (t.adicCompletion F) (B.coord k e) := by
      simp [PI.UnitaryApproxDefs.inclE, tcoord_tmul, Algebra.smul_def]
    rw [h2] at hue
    exact hI F t ((m : F) * B.coord k e) c u hu (by rw [map_mul, map_intCast]; exact hue)
  choose d hd a ha using hk
  let D : 𝓞 F := ∏ k, d k
  have hD : D ∈ t.asIdeal.primeCompl := prod_mem fun k _ => hd k
  choose q hq using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
  let β : _ → 𝓞 E := fun k => ⟨(n : E) * B k, hn k⟩
  have hcoeF : ∀ x : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) x : 𝓞 E) : E) = algebraMap F E (x : F) := by
    intro x
    first
    | rfl
    | rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have key : ∀ k, ((D : 𝓞 F) : F) * ((m : F) * B.coord k e) = (c : F) * ((a k * q k : 𝓞 F) : F) := by
    intro k
    have h1 : ((D : 𝓞 F) : F) = ((d k * q k : 𝓞 F) : F) := congrArg (fun x : 𝓞 F => (x : F)) (hq k)
    rw [h1]
    push_cast
    linear_combination (q k : F) * ha k
  refine ⟨algebraMap (𝓞 F) (𝓞 E) D, Submonoid.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E)) hD,
    ∑ k, algebraMap (𝓞 F) (𝓞 E) (a k * q k) * β k, ?_⟩
  have hy : ((∑ k, algebraMap (𝓞 F) (𝓞 E) (a k * q k) * β k : 𝓞 E) : E) =
      ∑ k, algebraMap F E ((a k * q k : 𝓞 F) : F) * ((n : E) * B k) := by
    show algebraMap (𝓞 E) E (∑ k, algebraMap (𝓞 F) (𝓞 E) (a k * q k) * β k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (hcoeF _) rfl
  rw [hcoeF, hy]
  conv_lhs => rw [← B.sum_repr e]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, ← Module.Basis.coord_apply]
  have hk2 := congrArg (algebraMap F E) (key k)
  push_cast at hk2 ⊢
  simp only [map_mul, map_intCast] at hk2 ⊢
  linear_combination ((n : E) * B k) * hk2
end PI.UnitaryGroupMassFormula.UJClassMass
