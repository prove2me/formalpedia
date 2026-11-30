-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:40.628791+00:00
-- url     : https://prove2.me/submissions/83d99ad5-2bbe-4de9-9b1f-081ca025cc19

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_af.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjPushMat
import Definitions.hex_d7.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WeightedEntrySubMemIdeal
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_58.hex_2e.Thm_UpperTheory_V_U3_conjBy_tor
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_69.hex_96.Thm_UpperTheory_V_UnitaryThreeInertia_algHom_mem_max
import Theorems.hex_9d.hex_84.Thm_UpperTheory_V_UnitaryThreeInertia_exists_wpres_of_coord
import Theorems.hex_be.hex_91.Thm_UpperTheory_V_UnitaryThreeInertia_isPt_push
import Theorems.hex_b6.hex_dd.Thm_UpperTheory_V_UnitaryThreeInertia_isPt_tor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
private theorem hom_ext_ker {Γ R : Type} [Group Γ] [CommRing R] {η : Γ →* ℤˣ} {c : Γ} (hc : η c = -1)
    {r r' : Γ →* GG 3 R} (h : ∀ g, (r g).right = (r' g).right) (e : (r c).mat = (r' c).mat)
    (h' : ∀ g, η g = 1 → (r g).mat = (r' g).mat) : r = r' := by
  have k : ∀ g, (r g).mat = (r' g).mat → r g = r' g := fun g hg =>
    SemidirectProduct.ext (Units.ext hg) (h g)
  refine MonoidHom.ext fun g => ?_
  rcases Int.units_eq_one_or (η g) with hg | hg
  · exact k g (h' g hg)
  · have h1 : η (g * c⁻¹) = 1 := by rw [map_mul, map_inv, hg, hc]; rfl
    rw [← inv_mul_cancel_right g c, map_mul r, map_mul r', k _ (h' _ h1), k c e]
private theorem scale_const {O R R' Γ : Type} [CommRing O] [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R']
    [Group Γ] (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ) (f f' : R →ₐ[O] R') (t : R'ˣ) (g : Γ) (a b : Fin 3) :
    f' (algebraMap O R ((r0 η Ψ g).mat a b)) = ((t ^ wt a b : R'ˣ) : R') * f (algebraMap O R ((r0 η Ψ g).mat a b)) := by
  rw [AlgHom.commutes, AlgHom.commutes]
  by_cases h : a = b
  · subst h
    simp [wt]
  · simp [GG.mat, tor_val, Matrix.diagonal_apply_ne _ h]
end

set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    ∀ (g₁ : Γ), F.Marked g₁ → ∀ {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (u : Γ →* GG 3 R), F.IsUniv g₁ u →
    ∃ W : WPres O ℤ R, F.Adapted u W ∧ Frame.Minimal W := by
  intro O _ _ _ _ _ _ G Γ ι _ _ _ _ _ _ _ _ _ _ _ _ _ F hF g₁ _ R _ _ _ u hu
  let x : {g // F.η g = 1} × Fin 3 × Fin 3 → R := fun s =>
    (u s.1).mat s.2.1 s.2.2 - algebraMap O R ((r0 F.η F.Ψ s.1).mat s.2.1 s.2.2)
  let w : {g // F.η g = 1} × Fin 3 × Fin 3 → ℤ := fun s => wt s.2.1 s.2.2
  have hpush : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R'), F.IsPt g₁ (push f u) := by
    intro R' _ _ _ f
    haveI : IsLocalHom f := ⟨fun a ha => by_contra fun hn => algHom_mem_max f (x := a) hn ha⟩
    exact isPt_push F f g₁ u hu.pt
  have hiff : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f f' : R →ₐ[O] R') (t : R'ˣ),
      (∀ s, f' (x s) = ((t ^ w s : R'ˣ) : R') * f (x s)) ↔ push f' u = conjBy (tor R' t) (push f u) := by
    intro R' _ _ _ f f' t
    refine ⟨fun h => hom_ext_ker hF.ηc (fun g => ((conjBy_tor (push f u) t).2.1 g).symm) ?_ fun g hg => ?_,
      fun h s => ?_⟩
    · rw [(hpush R' f').norm.atc, (isPt_tor F g₁ _ t (hpush R' f)).norm.atc]
    · ext a b
      rw [(conjBy_tor (push f u) t).1]
      have := h (⟨g, hg⟩, a, b)
      simp only [x, w, map_sub, mul_sub] at this
      rw [scale_const F.η F.Ψ f f' t, sub_left_inj] at this
      exact this
    · simp only [x, w, map_sub, mul_sub]
      rw [scale_const F.η F.Ψ f f' t, entry_mem u _ _ _ R' f f' t h]
  obtain ⟨W, h1, h2, h3⟩ := exists_wpres_of_coord (O := O) x w (fun s => hu.pt.red s.1 s.2.1 s.2.2)
    (fun R' _ _ _ f f' h => by
      have e := (hiff R' f' f 1).1 fun s => by simp [h s]
      have e' : push f u = push f' u := e.trans (MonoidHom.ext fun g => by simp [conjBy])
      exact (hu.univ R' _ (hpush R' f')).unique e' rfl)
    (fun R' _ _ _ f t => by
      obtain ⟨f', hf', -⟩ := hu.univ R' _ (isPt_tor F g₁ _ t (hpush R' f))
      exact ⟨f', (hiff R' f f' t).2 hf'⟩)
  refine ⟨W, ⟨fun i => ?_, fun j => Submodule.ext fun y => (h2 j y).trans ?_⟩, h3⟩
  · obtain ⟨s, e1, e2⟩ := h1 i
    exact ⟨s.1, s.2.1, s.2.2, s.1.2, e1, e2⟩
  · exact ⟨fun h R' _ _ _ f f' t e => h R' f f' t ((hiff R' f f' t).2 e),
      fun h R' _ _ _ f f' t e => h R' f f' t ((hiff R' f f' t).1 e)⟩
end UpperTheory.V.UnitaryThreeInertia
