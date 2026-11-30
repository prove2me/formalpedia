-- Prove2me | Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
-- name    : GroundTheory_PAdicHodge_ExtRobbaIsoLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:48.109432+00:00
-- url     : https://prove2.me/theorems/279d93ba-4134-5ed8-b94d-bea9c1fe247a
-- title:
--   Ext Robba Iso Lift
-- statement:
--   Definitions and structural lemmas for Ext Robba Iso Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaIsoLift.lean

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
import Theorems.hex_24.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_eq_of_mem
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res
import Theorems.hex_cb.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Edag
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
structure TeichIso where

  ψ : Γ ≃+* Γ

  g : L ≃+* L
  red_ψ : ∀ x, T.red (ψ x) = g (T.red x)
  ψ_π : ψ T.π = T.π
  norm_g : ∀ c, ‖g c‖ = ‖c‖
namespace TeichIso
variable {T}
def refl : T.TeichIso where
  ψ := RingEquiv.refl Γ
  g := RingEquiv.refl L
  red_ψ _ := rfl
  ψ_π := rfl
  norm_g _ := rfl
def comp (G₁ G₂ : T.TeichIso) : T.TeichIso where
  ψ := G₂.ψ.trans G₁.ψ
  g := G₂.g.trans G₁.g
  red_ψ x := by simp only [RingEquiv.trans_apply, G₁.red_ψ, G₂.red_ψ]
  ψ_π := by simp only [RingEquiv.trans_apply, G₂.ψ_π, G₁.ψ_π]
  norm_g c := by simp only [RingEquiv.trans_apply, G₁.norm_g, G₂.norm_g]
def symm (G : T.TeichIso) : T.TeichIso where
  ψ := G.ψ.symm
  g := G.g.symm
  red_ψ x := by
    apply G.g.injective
    rw [← G.red_ψ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  ψ_π := by rw [RingEquiv.symm_apply_eq, G.ψ_π]
  norm_g c := by rw [← G.norm_g, RingEquiv.apply_symm_apply]
variable (G : T.TeichIso)
@[simp] theorem refl_ψ (x : Γ) : (refl : T.TeichIso).ψ x = x := rfl
@[simp] theorem refl_g (c : L) : (refl : T.TeichIso).g c = c := rfl
@[simp] theorem comp_ψ (G₁ G₂ : T.TeichIso) (x : Γ) : (G₁.comp G₂).ψ x = G₁.ψ (G₂.ψ x) := rfl
@[simp] theorem comp_g (G₁ G₂ : T.TeichIso) (c : L) : (G₁.comp G₂).g c = G₁.g (G₂.g c) := rfl
@[simp] theorem symm_ψ (x : Γ) : G.symm.ψ x = G.ψ.symm x := rfl
@[simp] theorem symm_g (c : L) : G.symm.g c = G.g.symm c := rfl
theorem coeff_map (x : Γ) (n : ℕ) : T.coeff (G.ψ x) n = G.g (T.coeff x n) := by
  have hπ : G.ψ.toRingHom T.π = T.π * 1 := by rw [mul_one]; exact G.ψ_π
  have h1 := T.map_partialSum G.ψ.toRingHom G.g.toRingHom (fun y => G.red_ψ y) hπ x (n + 1)
  have h2 := T.map_sub_map_partialSum_mem G.ψ.toRingHom hπ x (n + 1)
  refine T.coeff_eq_of_mem (a := fun m => G.g (T.coeff x m)) ?_ n le_rfl
  have e : T.finSum (fun m => G.g (T.coeff x m)) (n + 1) =
      G.ψ.toRingHom (T.partialSum x (n + 1)) := by
    rw [h1]; simp [finSum]
  rw [e]; exact h2
theorem zcoeff_map (x : Γ) (n : ℤ) : T.zcoeff (G.ψ x) n = G.g (T.zcoeff x n) := by
  unfold zcoeff
  split_ifs
  · exact G.coeff_map x _
  · exact (map_zero G.g).symm
theorem isUnit_map_π : IsUnit ((algebraMap Γ T.B).comp G.ψ.toRingHom T.π) := by
  rw [RingHom.comp_apply]
  change IsUnit (algebraMap Γ T.B (G.ψ T.π))
  rw [G.ψ_π]
  exact IsLocalization.Away.algebraMap_isUnit T.π
def toBHom : T.B →+* T.B := IsLocalization.Away.lift T.π G.isUnit_map_π
theorem toBHom_algebraMap (x : Γ) :
    G.toBHom (algebraMap Γ T.B x) = algebraMap Γ T.B (G.ψ x) := by
  rw [toBHom, IsLocalization.Away.lift_eq]; rfl
theorem toBHom_comp (G₁ G₂ : T.TeichIso) : (G₁.comp G₂).toBHom = G₁.toBHom.comp G₂.toBHom :=
  IsLocalization.ringHom_ext (Submonoid.powers T.π) (RingHom.ext fun x => by
    simp [toBHom_algebraMap])
def toB : T.B ≃+* T.B :=
  RingEquiv.ofRingHom G.toBHom G.symm.toBHom
    (IsLocalization.ringHom_ext (Submonoid.powers T.π) (RingHom.ext fun x => by
      simp [toBHom_algebraMap]))
    (IsLocalization.ringHom_ext (Submonoid.powers T.π) (RingHom.ext fun x => by
      simp [toBHom_algebraMap]))
theorem toB_apply (b : T.B) : G.toB b = G.toBHom b := rfl
theorem toB_algebraMap (x : Γ) : G.toB (algebraMap Γ T.B x) = algebraMap Γ T.B (G.ψ x) :=
  G.toBHom_algebraMap x
theorem toB_comp (G₁ G₂ : T.TeichIso) (b : T.B) : (G₁.comp G₂).toB b = G₁.toB (G₂.toB b) := by
  rw [toB_apply, toB_apply, toB_apply, toBHom_comp]; rfl
theorem toB_eq_self (h : ∀ x, G.ψ x = x) (b : T.B) : G.toB b = b := by
  have : (G.toB : T.B →+* T.B) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers T.π) (RingHom.ext fun x => by
      simp [toB_algebraMap, h])
  exact congrArg (fun f : T.B →+* T.B => f b) this
theorem coeffB_toB (b : T.B) (k : ℤ) : T.coeffB (G.toB b) k = G.g (T.coeffB b k) := by
  obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π b
  have h' : G.toB b * algebraMap Γ T.B T.π ^ N = algebraMap Γ T.B (G.ψ x) := by
    have := congrArg G.toB hx
    rwa [map_mul, map_pow, toB_algebraMap, toB_algebraMap, G.ψ_π] at this
  rw [T.coeffB_eq h', T.coeffB_eq hx]
  exact G.zcoeff_map x _
theorem norm_coeffB_toB (b : T.B) (k : ℤ) : ‖T.coeffB (G.toB b) k‖ = ‖T.coeffB b k‖ := by
  rw [coeffB_toB, norm_g]
theorem convergesAt_coeffB_toB_iff {b : T.B} {ρ : ℝ} :
    ConvergesAt (T.coeffB (G.toB b)) ρ ↔ ConvergesAt (T.coeffB b) ρ := by
  simp only [ConvergesAt, G.norm_coeffB_toB]
theorem gaussNorm_coeffB_toB (b : T.B) (ρ : ℝ) :
    gaussNorm (T.coeffB (G.toB b)) ρ = gaussNorm (T.coeffB b) ρ := by
  simp only [gaussNorm, G.norm_coeffB_toB]
theorem toB_mem_Econ_iff {ρ : Set.Ioo (0 : ℝ) 1} {b : T.B} :
    G.toB b ∈ T.Econ ρ ↔ b ∈ T.Econ ρ :=
  G.convergesAt_coeffB_toB_iff
theorem toB_mem_Edag_iff {b : T.B} : G.toB b ∈ T.Edag ↔ b ∈ T.Edag := by
  simp only [mem_Edag, G.toB_mem_Econ_iff]
def edagEquiv : T.Edag ≃+* T.Edag where
  toFun b := ⟨G.toB (b : T.B), G.toB_mem_Edag_iff.2 b.2⟩
  invFun b := ⟨G.toB.symm (b : T.B),
    G.toB_mem_Edag_iff.1 (by rw [RingEquiv.apply_symm_apply]; exact b.2)⟩
  left_inv b := Subtype.ext (G.toB.symm_apply_apply (b : T.B))
  right_inv b := Subtype.ext (G.toB.apply_symm_apply (b : T.B))
  map_mul' b c := Subtype.ext (map_mul G.toB (b : T.B) c)
  map_add' b c := Subtype.ext (map_add G.toB (b : T.B) c)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
def econMap : T.Econ ρ0 →+* T.Econ ρ0 :=
  ((G.toB : T.B →+* T.B).comp (T.Econ ρ0).subtype).codRestrict _ fun b =>
    G.toB_mem_Econ_iff.2 b.2
theorem coe_econMap (b : T.Econ ρ0) : (G.econMap ρ0 b : T.B) = G.toB b := rfl
theorem uniformContinuous_econMap : UniformContinuous (G.econMap ρ0) := by
  refine uniformContinuous_iInf_rng.2 fun τ => ?_
  refine uniformContinuous_iInf_dom (i := τ) ?_
  refine (@Metric.uniformContinuous_iff _ _
    (T.gaussSeminorm ρ0 τ).toSeminormedRing.toPseudoMetricSpace
    (T.gaussSeminorm ρ0 τ).toSeminormedRing.toPseudoMetricSpace _).2 fun ε hε => ⟨ε, hε, ?_⟩
  intro a b hab
  rw [dist_uniformAt'] at hab ⊢
  rwa [coe_econMap, coe_econMap, ← map_sub, G.gaussNorm_coeffB_toB]
def extMap : T.RobbaExt ρ0 →+* T.RobbaExt ρ0 :=
  Completion.mapRingHom (G.econMap ρ0) (G.uniformContinuous_econMap ρ0).continuous
variable {ρ0}
theorem extMap_coe (b : T.Econ ρ0) :
    G.extMap ρ0 (b : T.RobbaExt ρ0) = ((G.econMap ρ0 b : T.Econ ρ0) : T.RobbaExt ρ0) :=
  Completion.mapRingHom_coe _ b
theorem res_extMap {ρ1 : Set.Ioo (0 : ℝ) 1} (h : (ρ1 : ℝ) ≤ ρ0) (x : T.RobbaExt ρ0) :
    T.res h (G.extMap ρ0 x) = G.extMap ρ1 (T.res h x) :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_res _).comp Completion.continuous_map)
      (Completion.continuous_map.comp (T.continuous_res _)))
    fun b => by rw [extMap_coe, res_coe, res_coe, extMap_coe]; rfl
theorem extMap_comp (G₁ G₂ : T.TeichIso) (x : T.RobbaExt ρ0) :
    (G₁.comp G₂).extMap ρ0 x = G₁.extMap ρ0 (G₂.extMap ρ0 x) :=
  Completion.induction_on x
    (isClosed_eq Completion.continuous_map (Completion.continuous_map.comp Completion.continuous_map))
    fun b => by
      rw [extMap_coe, extMap_coe, extMap_coe]
      congr 1
      exact Subtype.ext (toB_comp G₁ G₂ (b : T.B))
theorem extMap_eq_self (h : ∀ x, G.ψ x = x) (y : T.RobbaExt ρ0) : G.extMap ρ0 y = y :=
  Completion.induction_on y (isClosed_eq Completion.continuous_map continuous_id) fun b => by
    rw [extMap_coe]
    congr 1
    exact Subtype.ext (G.toB_eq_self h (b : T.B))
def tildeMap : T.RobbaTilde →+* T.RobbaTilde :=
  Ring.DirectLimit.lift (fun i : RadIdx => T.RobbaExt (OrderDual.ofDual i))
    (fun i j h => T.resSys i j h) T.RobbaTilde
    (fun i => (T.ofRad (OrderDual.ofDual i)).comp (G.extMap (OrderDual.ofDual i)))
    fun i j hij x => by
      simp only [RingHom.comp_apply, resSys]
      rw [← G.res_extMap, T.ofRad_res]
theorem tildeMap_ofRad (σ : Set.Ioo (0 : ℝ) 1) (x : T.RobbaExt σ) :
    G.tildeMap (T.ofRad σ x) = T.ofRad σ (G.extMap σ x) := by
  exact Ring.DirectLimit.lift_of ..
theorem tildeMap_comp (G₁ G₂ : T.TeichIso) (x : T.RobbaTilde) :
    (G₁.comp G₂).tildeMap x = G₁.tildeMap (G₂.tildeMap x) := by
  obtain ⟨σ, y, rfl⟩ := T.exists_ofRad x
  rw [tildeMap_ofRad, tildeMap_ofRad, tildeMap_ofRad, extMap_comp]
theorem tildeMap_eq_self (h : ∀ x, G.ψ x = x) (x : T.RobbaTilde) : G.tildeMap x = x := by
  obtain ⟨σ, y, rfl⟩ := T.exists_ofRad x
  rw [tildeMap_ofRad, G.extMap_eq_self h]
theorem tildeMap_symm_tildeMap (x : T.RobbaTilde) : G.symm.tildeMap (G.tildeMap x) = x := by
  rw [← tildeMap_comp]
  exact tildeMap_eq_self _ (fun y => by simp) x
theorem tildeMap_tildeMap_symm (x : T.RobbaTilde) : G.tildeMap (G.symm.tildeMap x) = x := by
  rw [← tildeMap_comp]
  exact tildeMap_eq_self _ (fun y => by simp) x
def tildeEquiv : T.RobbaTilde ≃+* T.RobbaTilde :=
  RingEquiv.ofRingHom G.tildeMap G.symm.tildeMap (RingHom.ext G.tildeMap_tildeMap_symm)
    (RingHom.ext G.tildeMap_symm_tildeMap)
variable (F : T.TeichFrob)
end TeichIso
end TeichLift
end GroundTheory.PAdicHodge


