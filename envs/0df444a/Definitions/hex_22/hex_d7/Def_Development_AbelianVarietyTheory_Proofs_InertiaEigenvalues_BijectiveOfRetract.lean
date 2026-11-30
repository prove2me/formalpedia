-- Prove2me | Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:39.063147+00:00
-- url     : https://prove2.me/theorems/22d781f7-2e49-54ec-8a49-8201309640ea
-- title:
--   Bijective Of Retract
-- statement:
--   Definitions and structural lemmas for Bijective Of Retract, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveOfRetract.lean

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
namespace GlobalTheory.FunctorialityH2
section Functor
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
variable {M'' : Type*} [AddCommGroup M''] [Module R M''] [TopologicalSpace M'']
  [IsTopologicalAddGroup M''] [ContinuousConstSMul R M'']
variable (rho : Representation R G M) (rho' : Representation R G M')
  (rho'' : Representation R G M'')
theorem map_H2_congr {u v : M →ₗ[R] M'} (huv : u = v) (hu : Continuous u)
    (hue : ∀ g m, u (rho g m) = rho' g (u m)) (hv : Continuous v)
    (hve : ∀ g m, v (rho g m) = rho' g (v m)) :
    mapH2 rho rho' u hu hue = mapH2 rho rho' v hv hve := by
  subst huv; rfl
theorem map_H2_add (u v : M →ₗ[R] M') (hu : Continuous u)
    (hue : ∀ g m, u (rho g m) = rho' g (u m)) (hv : Continuous v)
    (hve : ∀ g m, v (rho g m) = rho' g (v m)) (huv : Continuous (u + v))
    (huve : ∀ g m, (u + v) (rho g m) = rho' g ((u + v) m)) :
    mapH2 rho rho' (u + v) huv huve = mapH2 rho rho' u hu hue + mapH2 rho rho' v hv hve := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
  rfl
theorem map_H2_smul (c : R) (u : M →ₗ[R] M') (hu : Continuous u)
    (hue : ∀ g m, u (rho g m) = rho' g (u m)) (hcu : Continuous (c • u))
    (hcue : ∀ g m, (c • u) (rho g m) = rho' g ((c • u) m)) :
    mapH2 rho rho' (c • u) hcu hcue = c • mapH2 rho rho' u hu hue := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
  rfl
end Functor
section Phi
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ)
theorem cont_span (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [ContinuousSMul O M] (m : M) : Continuous (LinearMap.toSpanSingleton O M m) :=
  continuous_id.smul continuous_const
theorem span_twist (M : Type) [AddCommGroup M] [Module O M] (m : M) (g : G) (a : O) :
    LinearMap.toSpanSingleton O M m (twist ε O g a) =
      twist ε M g (LinearMap.toSpanSingleton O M m a) := by
  show ((ε g : O) • a) • m = (ε g : O) • (a • m)
  rw [smul_assoc]
variable (z : H2 (twist ε O))
def phi (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul O M] [ContinuousSMul O M] : M →ₗ[O] H2 (twist ε M) where
  toFun m := mapH2 (twist ε O) (twist ε M) (LinearMap.toSpanSingleton O M m) (cont_span M m)
    (span_twist ε M m) z
  map_add' m m' := by
    rw [map_H2_congr (twist ε O) (twist ε M) (LinearMap.ext fun a => by simp [smul_add] :
        LinearMap.toSpanSingleton O M (m + m') =
          LinearMap.toSpanSingleton O M m + LinearMap.toSpanSingleton O M m')
      (cont_span M _) (span_twist ε M _) ((cont_span M m).add (cont_span M m'))
      (fun g a => by simp only [LinearMap.add_apply, span_twist, map_add]),
      map_H2_add _ _ _ _ (cont_span M m) (span_twist ε M m) (cont_span M m') (span_twist ε M m')]
    rfl
  map_smul' c m := by
    rw [map_H2_congr (twist ε O) (twist ε M) (LinearMap.ext fun a => by simp [smul_comm a c m] :
        LinearMap.toSpanSingleton O M (c • m) = c • LinearMap.toSpanSingleton O M m)
      (cont_span M _) (span_twist ε M _) ((cont_span M m).const_smul c)
      (fun g a => by simp only [LinearMap.smul_apply, span_twist, map_smul]),
      map_H2_smul _ _ c _ (cont_span M m) (span_twist ε M m)]
    rfl
end Phi
section Retract
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ) (z : H2 (twist ε O))
end Retract
end GlobalTheory.FunctorialityH2


