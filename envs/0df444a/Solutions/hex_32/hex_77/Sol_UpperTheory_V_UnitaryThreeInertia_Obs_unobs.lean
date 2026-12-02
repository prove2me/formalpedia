-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.unobs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:57:07.401367+00:00
-- url     : https://prove2.me/submissions/3c4a59a6-89be-46bb-9d59-52ba3c774156

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_e0.hex_44.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_act_val
import Theorems.hex_7a.hex_cd.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_mul_mat
import Theorems.hex_b7.hex_4d.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_mul_right
import Theorems.hex_55.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_add
import Theorems.hex_60.hex_02.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_hom
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_2d.hex_05.Thm_UpperTheory_V_UnitaryThreeInertia_locAt_deform_d
import Theorems.hex_cb.hex_8f.Thm_UpperTheory_V_UnitaryThreeInertia_locAt_deform_u
import Theorems.hex_4d.hex_a8.Thm_UpperTheory_V_UnitaryThreeInertia_triangular_condition_at_l_of_first_order_deformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
namespace UpperTheory.V.UnitaryThreeInertia.Obs
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CharZero O] [Finite (ResidueField O)] {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι) (hF : F.Ok)
    (hV : F.LocVan) {R : Type} [CommRing R] [Algebra O R] [IsCO O R] {ε : ResidueField O →ₗ[O] R} (h : Sm ε) (j : ℤ)
    (s : Γ → GG 3 R) (hs : ∀ g, (s g).right = F.η g)
    (hr : ∀ g, EntIn (maximalIdeal R) ((s g).mat - ((r0 F.η F.Ψ g).mat).map (algebraMap O R)))
    (hc : IsLocallyConstant fun g => (s g).mat)
    (ρ : ∀ v, F.D v →* GG 3 R) (hρ : ∀ v, Red (F.ηv v) (F.Ψv v) (ρ v)) (hl : ∀ v, F.LocAt v (ρ v))
    (κ : Γ × Γ → Gb (ResidueField O) j) (a : ∀ v, F.D v → Gb (ResidueField O) j)
    (hK : ∀ g g', s g * s g' = h.ex (κ (g, g')).val * s (g * g'))
    (hA : ∀ v g, s (F.loc v g) = h.ex (a v g).val * ρ v g) (hB : (κ, a) ∈ F.framedTwoCoboundaries j) :
    ∃ r : Γ →* GG 3 R, F.Cond r ∧ IsLocallyConstant (mats r) ∧ ∀ g, ∃ Y, r g = h.ex Y * s g := by
  classical
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hB
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hz
  have hva : ∀ x x' : Gb (ResidueField O) j, (x + x').val = x.val + x'.val := fun _ _ => rfl
  have hvs : ∀ x x' : Gb (ResidueField O) j, (x - x').val = x.val - x'.val := fun _ _ => rfl
  have hκ : κ = d1 (F.gbar j) f := by
    have e := congrArg Prod.fst hyz
    simpa using e.symm
  have ha : ∀ v g, a v g = f (F.loc v g) + w v g := by
    intro v g
    have e := congrArg (fun p => p.2 v g) hyz
    simpa [Frame.res1] using e.symm
  have hwv : ∀ v, w v ∈ F.ZL j v := fun v => hw v (Set.mem_univ v)
  let b : Γ → Matrix (Fin 3) (Fin 3) (ResidueField O) := fun g => (f g).val
  have hK' : ∀ g g', s g * s g' = h.ex (act F.η F.Ψ g (b g') - b (g * g') + b g) * s (g * g') := by
    intro g g'
    rw [hK, hκ]
    congr 2
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, b, hva, hvs, Frame.gbar, Frame.Ψbar, act_val]
  obtain ⟨r, hrg⟩ := h.hom F.η F.Ψ s hs hr b hK'
  have hred : Red F.η F.Ψ r := by
    refine ⟨fun g => by rw [hrg, h.ex_mul_right, hs], fun g => ?_⟩
    intro p q
    rw [hrg, h.ex_mul_mat, add_mul, one_mul, add_sub_right_comm, Matrix.add_apply]
    refine Ideal.add_mem _ (hr g p q) ?_
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h.mem _)
  have hf0 : ε 1 ∈ maximalIdeal R := h.mem 1
  have hk0 : ∀ x ∈ maximalIdeal R, x * ε 1 = 0 := fun x hx => h.kill x hx 1
  have hloc : ∀ v, F.LocAt v (r.comp (F.loc v)) := by
    intro v
    have hdef : IsDeform (ρ v) (fun g => ((w v g).val).map ε) (r.comp (F.loc v)) := by
      intro g
      have e1 : (r.comp (F.loc v)) g = h.ex (w v g).val * ρ v g := by
        rw [MonoidHom.comp_apply, hrg, hA, ← mul_assoc, ← h.ex_add, ha, hva]
        congr 2
        abel
      rw [e1]
      exact ⟨h.ex_mul_right _ _, h.ex_mul_mat _ _⟩
    have hcoef : ∀ (g : F.D v) (p q : Fin 3), ∃ o, residue O o = (w v g).val p q ∧
        (fun g => ((w v g).val).map ε) g p q = o • ε 1 := by
      intro g p q
      obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective ((w v g).val p q)
      refine ⟨o, ho, ?_⟩
      simp only [Matrix.map_apply]
      rw [← ho, ← map_smul, Algebra.smul_def, mul_one]
      rfl
    by_cases hv : v = F.vl
    · exact triangular_condition_at_l_of_first_order_deformation F hF hV (ε 1) hk0 hf0 j v hv (ρ v) _ (w v) _ (hρ v) (hl v) (hwv v) hcoef hdef
    · by_cases hS : v ∈ F.Sb
      · exact locAt_deform_d F hF hV (ε 1) hk0 hf0 j v hS (ρ v) _ (w v) _ (hρ v) (hl v) (hwv v) hcoef hdef
      · have hT : v ∉ F.Tb := by simp [Frame.Tb, hv, hS]
        exact locAt_deform_u F hF hV (ε 1) hk0 hf0 j v hT (ρ v) _ (w v) _ (hρ v) (hl v) (hwv v) hcoef hdef
  have hbl : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).2 hf
  refine ⟨r, ⟨hred, hloc⟩, ?_, fun g => ⟨-b g, hrg g⟩⟩
  have e2 : mats r = fun g => (1 + (-(f g).val).map ε) * (s g).mat := funext fun g => by
    simp only [mats]
    rw [hrg, h.ex_mul_mat]
  rw [e2]
  exact IsLocallyConstant.comp₂ hbl hc (fun x y => (1 + (-x.val).map ε) * y)
end UpperTheory.V.UnitaryThreeInertia.Obs
