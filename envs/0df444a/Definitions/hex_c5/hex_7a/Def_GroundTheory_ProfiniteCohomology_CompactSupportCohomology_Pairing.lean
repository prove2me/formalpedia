-- Prove2me | Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
-- name    : GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:01:54.469919+00:00
-- url     : https://prove2.me/theorems/c57a77d0-0f12-57a3-828a-b88dd31c3594
-- title:
--   Pairing
-- statement:
--   Definitions and structural lemmas for Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/Pairing.lean

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
section Elements
variable (K : CochainComplex (ModuleCat.{u} k) ℕ)
theorem iCycles_hom_injective (n : ℕ) : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance
theorem homologyπ_hom_surjective (n : ℕ) : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance
theorem iCycles_toCycles_hom_apply (i n : ℕ) (a : K.X i) :
    (K.iCycles n).hom ((K.toCycles i n).hom a) = (K.d i n).hom a :=
  hom_apply_hom_apply_of_comp_eq (K.toCycles_i i n) a
theorem homologyπ_toCycles_hom_apply (i n : ℕ) (a : K.X i) :
    (K.homologyπ n).hom ((K.toCycles i n).hom a) = 0 :=
  hom_apply_hom_apply_of_comp_eq (K.toCycles_comp_homologyπ i n) a
noncomputable def descHomologyNat {r : ℕ} {T : Type u} [AddCommGroup T] [Module k T]
    (L : K.cycles r →ₗ[k] T) (hL : ∀ i, i + 1 = r → ∀ a, L ((K.toCycles i r).hom a) = 0) :
    K.homology r →ₗ[k] T :=
  ((K.homologyIsCokernel _ r rfl).desc (CokernelCofork.ofπ (ModuleCat.ofHom L) (by
    by_cases hr : (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev r) r
    · exact ModuleCat.hom_ext (LinearMap.ext fun a => hL _ hr a)
    · rw [K.toCycles_eq_zero hr]
      exact zero_comp))).hom
theorem descHomologyNat_homologyπ {r : ℕ} {T : Type u} [AddCommGroup T] [Module k T]
    (L : K.cycles r →ₗ[k] T) (hL : ∀ i, i + 1 = r → ∀ a, L ((K.toCycles i r).hom a) = 0)
    (x : K.cycles r) : descHomologyNat K L hL ((K.homologyπ r).hom x) = L x :=
  ConcreteCategory.congr_hom (Cofork.IsColimit.π_desc (K.homologyIsCokernel _ r rfl)) x
end Elements
structure LeibnizPairing (M N P : CochainComplex (ModuleCat.{u} k) ℕ) where

  μ : ∀ {r s n : ℕ}, r + s = n → M.X r →ₗ[k] N.X s →ₗ[k] P.X n

  leibniz : ∀ {r s n : ℕ} (h : r + s = n) (x : M.X r) (y : N.X s),
    (P.d n (n + 1)).hom (μ h x y) =
      μ (by omega) ((M.d r (r + 1)).hom x) y + (-1 : k) ^ r • μ (by omega) x ((N.d s (s + 1)).hom y)
namespace LeibnizPairing
variable {M N P : CochainComplex (ModuleCat.{u} k) ℕ} (μ : LeibnizPairing M N P)
theorem d_μ_cycles {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    (P.d n (n + 1)).hom (μ.μ h ((M.iCycles r).hom x) ((N.iCycles s).hom y)) = 0 := by
  rw [μ.leibniz, iCycles_d_apply, iCycles_d_apply, map_zero, LinearMap.zero_apply, map_zero,
    smul_zero, add_zero]
noncomputable def cyclesProduct {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    P.cycles n :=
  P.cyclesMk (μ.μ h ((M.iCycles r).hom x) ((N.iCycles s).hom y)) (n + 1) (by simp)
    (μ.d_μ_cycles h x y)
theorem iCycles_cyclesProduct {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    (P.iCycles n).hom (μ.cyclesProduct h x y) = μ.μ h ((M.iCycles r).hom x) ((N.iCycles s).hom y) :=
  P.i_cyclesMk _ _ _ _
noncomputable def cycles {r s n : ℕ} (h : r + s = n) :
    M.cycles r →ₗ[k] N.cycles s →ₗ[k] P.cycles n :=
  LinearMap.mk₂ k (μ.cyclesProduct h)
    (fun x x' y => iCycles_hom_injective P n (by simp [iCycles_cyclesProduct]))
    (fun c x y => iCycles_hom_injective P n (by simp [iCycles_cyclesProduct]))
    (fun x y y' => iCycles_hom_injective P n (by simp [iCycles_cyclesProduct]))
    (fun c x y => iCycles_hom_injective P n (by simp [iCycles_cyclesProduct]))
@[simp]
theorem iCycles_cycles {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    (P.iCycles n).hom (μ.cycles h x y) = μ.μ h ((M.iCycles r).hom x) ((N.iCycles s).hom y) :=
  μ.iCycles_cyclesProduct h x y
theorem cycles_toCycles_left {r s n i m : ℕ} (h : r + s = n) (hi : i + 1 = r) (hm : i + s = m)
    (hmn : m + 1 = n) (a : M.X i) (y : N.cycles s) :
    μ.cycles h ((M.toCycles i r).hom a) y =
      (P.toCycles m n).hom (μ.μ hm a ((N.iCycles s).hom y)) := by
  subst hi hmn
  apply iCycles_hom_injective P
  rw [iCycles_cycles, iCycles_toCycles_hom_apply, iCycles_toCycles_hom_apply, μ.leibniz hm,
    iCycles_d_apply, map_zero, smul_zero, add_zero]
theorem cycles_toCycles_right {r s n j m : ℕ} (h : r + s = n) (hj : j + 1 = s) (hm : r + j = m)
    (hmn : m + 1 = n) (x : M.cycles r) (b : N.X j) :
    μ.cycles h x ((N.toCycles j s).hom b) =
      (-1 : k) ^ r • (P.toCycles m n).hom (μ.μ hm ((M.iCycles r).hom x) b) := by
  subst hj hmn
  apply iCycles_hom_injective P
  rw [iCycles_cycles, map_smul, iCycles_toCycles_hom_apply, iCycles_toCycles_hom_apply,
    μ.leibniz hm, iCycles_d_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
noncomputable def homologyPairing {r s n : ℕ} (h : r + s = n) :
    N.homology s →ₗ[k] M.cycles r →ₗ[k] P.homology n :=
  descHomologyNat N ((μ.cycles h).compr₂ (P.homologyπ n).hom).flip fun j hj b => by
    ext x
    change (P.homologyπ n).hom (μ.cycles h x ((N.toCycles j s).hom b)) = 0
    rw [μ.cycles_toCycles_right h hj rfl (by omega), map_smul, homologyπ_toCycles_hom_apply,
      smul_zero]
theorem homologyPairing_homology_class {r s n : ℕ} (h : r + s = n) (x : M.cycles r) (y : N.cycles s) :
    μ.homologyPairing h ((N.homologyπ s).hom y) x = (P.homologyπ n).hom (μ.cycles h x y) := by
  rw [homologyPairing, descHomologyNat_homologyπ]
  rfl
noncomputable def homology {r s n : ℕ} (h : r + s = n) :
    M.homology r →ₗ[k] N.homology s →ₗ[k] P.homology n :=
  descHomologyNat M (μ.homologyPairing h).flip fun i hi a => by
    ext z
    obtain ⟨y, rfl⟩ := homologyπ_hom_surjective N s z
    change μ.homologyPairing h ((N.homologyπ s).hom y) ((M.toCycles i r).hom a) = 0
    rw [homologyPairing_homology_class, μ.cycles_toCycles_left h hi rfl (by omega),
      homologyπ_toCycles_hom_apply]
end LeibnizPairing
section TwoSequences
variable {SM SN : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
  {P : CochainComplex (ModuleCat.{u} k) ℕ}
variable (μ : LeibnizPairing SM.X₂ SN.X₂ P) (μ₁ : LeibnizPairing SM.X₁ SN.X₃ P)
  (μ₃ : LeibnizPairing SM.X₃ SN.X₁ P)
end TwoSequences
end GroundTheory.ProfCoh


