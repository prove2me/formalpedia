-- Prove2me | Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:34.857242+00:00
-- url     : https://prove2.me/theorems/ce58e25c-ee86-5ec7-bd30-5f0207f6306b
-- title:
--   LConv Irr Pre
-- statement:
--   Definitions and structural lemmas for LConv Irr Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1e.hex_68.Thm_GlobalTheory_SmGL_Model_completion
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
namespace DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
def IsPsd (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) : Prop := (∀ x y, starRingEnd ℂ (B x y) = B y x) ∧ ∀ x, 0 ≤ (B x x).re
def Pre (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (_ : IsPsd B) : Type := M
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
instance : AddCommGroup (Pre B hB) := inferInstanceAs (AddCommGroup M)
instance : Module ℂ (Pre B hB) := inferInstanceAs (Module ℂ M)
instance core : PreInnerProductSpace.Core ℂ (Pre B hB) where
  inner x y := B x y
  conj_inner_symm x y := hB.1 y x
  re_inner_nonneg x := hB.2 x
  add_left x y z := LinearMap.map_add₂ B x y z
  smul_left x y r := (LinearMap.map_smulₛₗ₂ B r x y).trans (smul_eq_mul _ _)
instance : SeminormedAddCommGroup (Pre B hB) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : InnerProductSpace ℂ (Pre B hB) := InnerProductSpace.ofCore (core B hB)
abbrev Hs := Completion (Pre B hB)
def iota : M →ₗ[ℂ] Hs B hB := (Completion.toComplL : Pre B hB →L[ℂ] Hs B hB).toLinearMap
theorem iota_apply (x : M) : iota B hB x = ((show Pre B hB from x : Pre B hB) : Hs B hB) := rfl
theorem ind {p : Hs B hB → Prop} (hp : IsClosed {y | p y}) (h : ∀ x : M, p (iota B hB x)) (y : Hs B hB) :
    p y :=
  Completion.induction_on y hp fun a => h a
theorem ext_iota {T S : Hs B hB →L[ℂ] Hs B hB} (h : ∀ x, T (iota B hB x) = S (iota B hB x)) : T = S :=
  ContinuousLinearMap.ext fun y => ind B hB (p := fun y => T y = S y) (isClosed_eq T.continuous S.continuous) h y
variable {G : Type} [Group G] (ρ : Representation ℂ G M)
theorem rho_mul (g h : G) (x : M) : ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
theorem rho_one (x : M) : ρ 1 x = x := by rw [map_one]; rfl
variable (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
def rhoP (g : G) : Pre B hB →ₗ[ℂ] Pre B hB := ρ g
include hinv in
theorem norm_rhoP (g : G) (x : Pre B hB) : ‖rhoP B hB ρ g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  rw [show ⟪rhoP B hB ρ g x, rhoP B hB ρ g x⟫_ℂ = ⟪x, x⟫_ℂ from hinv g x x]
def piF (g : G) : Hs B hB →L[ℂ] Hs B hB :=
  (LinearMap.mkContinuous (rhoP B hB ρ g) 1 fun x => by rw [one_mul, norm_rhoP B hB ρ hinv]).completion
theorem piF_iota (g : G) (x : M) : piF B hB ρ hinv g (iota B hB x) = iota B hB (ρ g x) := by
  rw [iota_apply, piF, ContinuousLinearMap.completion_apply_coe]; rfl
def pi : G →* (Hs B hB →L[ℂ] Hs B hB) where
  toFun := piF B hB ρ hinv
  map_one' := ext_iota B hB fun x => by rw [piF_iota, rho_one]; rfl
  map_mul' g h := ext_iota B hB fun x => by
    rw [ContinuousLinearMap.mul_apply, piF_iota, piF_iota, piF_iota, rho_mul]
end DiscreteGroups.sglob.LConv.IrreduciblePresentation


