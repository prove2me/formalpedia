-- Prove2me | Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
-- name    : Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T14:24:18.279634+00:00
-- url     : https://prove2.me/theorems/54424f4f-58f9-51f2-acf7-c3850788fe8f
-- title:
--   Principal Level Lattice
-- statement:
--   Definitions and structural lemmas for Principal Level Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrincipalLevelLattice.lean

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
def principalHermitianLattice : Formalism.BasicNotions.HLat K := toHLat (X.XE cr b) (X.data cr b).RR
def jEEx (σ : K →+* ℂ) : (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) →ₛₗ[σ] X.EE :=
  (X.iC cr b Bs.μ0).comp (cptL σ _)
structure RowsId (c : ℂ →+* ℂ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  c_cases : c = RingHom.id ℂ ∨ c = starRingEnd ℂ
  e : E →ₛₗ[c] X.EE
  range_e : Set.range e = (X.EEl b : Set X.EE)
  inner_e : ∀ x y : E, ⟪e x, e y⟫_ℂ = ((X.nP b : ℝ) : ℂ) * c ⟪x, y⟫_ℂ
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem RowsId.c_c (I : RowsId X b c E) (z : ℂ) : c (c z) = z := by
  rcases I.c_cases with rfl | rfl <;> simp
theorem RowsId.e_injective (I : RowsId X b c E) (hn : 0 < X.nP b) : Function.Injective I.e := by
  intro x y hxy
  have h0 : I.e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h1 := I.inner_e (x - y) (x - y)
  rw [h0, inner_zero_left] at h1
  have hne : ((X.nP b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : c ⟪x - y, x - y⟫_ℂ = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hne
    · exact h
  have h3 : ⟪x - y, x - y⟫_ℂ = 0 := by rw [← I.c_c ⟪x - y, x - y⟫_ℂ, h2, map_zero]
  rw [inner_self_eq_zero, sub_eq_zero] at h3
  exact h3
variable (X b)
theorem iC_mem_range (h2 : X.H2 cr b) (I : RowsId X b c E) (y : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → ℂ) :
    ∃ w, I.e w = X.iC cr b Bs.μ0 y := by
  have hy : X.iC cr b Bs.μ0 y ∈ (X.EEl b : Set X.EE) := by
    rw [← h2.2.2]
    exact LinearMap.mem_range_self _ y
  rw [← I.range_e] at hy
  obtain ⟨w, hw⟩ := hy
  exact ⟨w, hw⟩
def rowsMap (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) : (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → ℂ) →ₛₗ[c] E where
  toFun y := Classical.choose (iC_mem_range X cr b h2 I y)
  map_add' y z := I.e_injective hn (by
    have h1 := Classical.choose_spec (iC_mem_range X cr b h2 I (y + z))
    have h3 := Classical.choose_spec (iC_mem_range X cr b h2 I y)
    have h4 := Classical.choose_spec (iC_mem_range X cr b h2 I z)
    rw [h1, map_add I.e, h3, h4, map_add])
  map_smul' a y := I.e_injective hn (by
    have h1 := Classical.choose_spec (iC_mem_range X cr b h2 I (a • y))
    have h3 := Classical.choose_spec (iC_mem_range X cr b h2 I y)
    rw [h1, map_smulₛₗ I.e, h3, I.c_c, map_smul])
def jEE (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a)) :
    (Fin ((lv (fc X.zs) b).dQ Bs.μ0) → K) →ₛₗ[σ] E where
  toFun x := rowsMap X cr b h2 I hn (cptL Bs.v0.embedding _ x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    show rowsMap X cr b h2 I hn (cptL Bs.v0.embedding _ (a • x)) = σ a • rowsMap X cr b h2 I hn (cptL Bs.v0.embedding _ x)
    rw [map_smulₛₗ, map_smulₛₗ, hc a, I.c_c]
end Formalism.IndefR.Cx.PrincipalLevelLattice
end


