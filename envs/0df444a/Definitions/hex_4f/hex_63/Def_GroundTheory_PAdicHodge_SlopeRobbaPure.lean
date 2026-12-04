-- Prove2me | Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
-- name    : GroundTheory_PAdicHodge_SlopeRobbaPure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:40:00.57478+00:00
-- url     : https://prove2.me/theorems/4f632e0c-0798-52dd-ae93-38fd8af029e0
-- title:
--   Slope Robba Pure
-- statement:
--   Definitions and structural lemmas for Slope Robba Pure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_ad.hex_86.Thm_GroundTheory_PAdicHodge_FrobeniusLift_gaussNorm_phi
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_f8.hex_51.Thm_GroundTheory_PAdicHodge_PhiModule_finite_of_saturated
import Theorems.hex_21.hex_9c.Thm_GroundTheory_PAdicHodge_PhiModule_finite_subquot
import Theorems.hex_cd.hex_0f.Thm_GroundTheory_PAdicHodge_PhiModule_free_of_saturated
import Theorems.hex_a7.hex_aa.Thm_GroundTheory_PAdicHodge_PhiModule_free_subquot
import Theorems.hex_eb.hex_3e.Thm_GroundTheory_PAdicHodge_PhiModule_iterate_succ_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_3a.hex_25.Thm_GroundTheory_PAdicHodge_Robba_isUnit_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
namespace FrobeniusLift
variable (F : FrobeniusLift K)
theorem gaussNorm_phi_unit (u : (Robba K)ˣ) :
    Robba.norm1 (F.phi u) = Robba.norm1 (u : Robba K) :=
  gaussNorm_phi (Robba.unit_mem_bounded u)
theorem gaussNorm_phi_pow_unit (d : ℕ) (u : (Robba K)ˣ) :
    Robba.norm1 ((F.phi ^ d) u) = Robba.norm1 (u : Robba K) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    have hu : IsUnit ((F.phi ^ d) (u : Robba K)) := u.isUnit.map _
    have := F.gaussNorm_phi_unit hu.unit
    rw [IsUnit.unit_spec] at this
    rw [this, ih]
def unitOrd : PhiModule.UnitOrd (Robba K) F.phi := Robba.unitOrd F.phi F.gaussNorm_phi_unit
def unitOrdPow (d : ℕ) : PhiModule.UnitOrd (Robba K) (F.phi ^ d) :=
  Robba.unitOrd (F.phi ^ d) (F.gaussNorm_phi_pow_unit d)
end FrobeniusLift
namespace PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}
theorem IsStable.iterate [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {Φ : M →ₛₗ[φ] M} {N : Submodule R M} (h : IsStable Φ N) : ∀ d, IsStable (iterate Φ d) N
  | 0 => fun x hx => hx
  | d + 1 => fun x hx => by rw [iterate_succ_apply]; exact h _ (IsStable.iterate h d x hx)
theorem IsStable.smul {M : Type*} [AddCommGroup M] [Module R M] {ψ : R →+* R} {Ψ : M →ₛₗ[ψ] M}
    {N : Submodule R M} (h : IsStable Ψ N) (c : R) : IsStable (c • Ψ) N :=
  fun x hx => N.smul_mem c (h x hx)
end PhiModule
namespace PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
def twistUnit (c : ℤ) : (Robba K)ˣ :=
  (Robba.isUnit_single 0 (zpow_ne_zero (-c) (dvUnif_ne_zero (K := K)))).unit
def twistIter (Φ : M →ₛₗ[F.phi] M) (s : ℚ) : M →ₛₗ[F.phi ^ s.den] M :=
  (twistUnit (K := K) s.num : Robba K) • iterate Φ s.den
def IsPure (Φ : M →ₛₗ[F.phi] M) (s : ℚ) : Prop := IsEtale (twistIter F Φ s)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}
def degSub (v : UnitOrd (Robba K) F.phi) (Φ : M →ₛₗ[F.phi] M) (N : Submodule (Robba K) M)
    (h : IsStable Φ N) [Module.IsTorsionFree (Robba K) (M ⧸ N)] : ℤ :=
  letI := free_of_saturated N
  letI := finite_of_saturated N
  deg v (restrict Φ N h)
variable (F) in

def IsSemistable (Φ : M →ₛₗ[F.phi] M) : Prop :=
  IsPhiModule Φ ∧ ∀ (N : Submodule (Robba K) M) (h : IsStable Φ N)
    [Module.IsTorsionFree (Robba K) (M ⧸ N)],
    deg F.unitOrd Φ * (finrank (Robba K) N : ℤ) ≤ degSub F.unitOrd Φ N h * finrank (Robba K) M
end PhiModule
namespace PhiModule
variable {F : FrobeniusLift K}
variable {A B : Type*} [AddCommGroup A] [Module (Robba K) A] [Module.Free (Robba K) A]
  [Module.Finite (Robba K) A] [AddCommGroup B] [Module (Robba K) B] [Module.Free (Robba K) B]
  [Module.Finite (Robba K) B]
section Subquotients
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
def subquotMap {P X Z Y : Submodule (Robba K) M} (hXY : X ≤ Y) (hPZ : P ≤ Z) :
    (X ⧸ inSub P X) →ₗ[Robba K] (Y ⧸ inSub Z Y) :=
  (inSub P X).mapQ (inSub Z Y) (Submodule.inclusion hXY) fun _ hx => hPZ hx
variable (F) in

def IsPureSubquot (Φ : M →ₛₗ[F.phi] M) (N N' : Submodule (Robba K) M) (h : IsStable Φ N)
    (h' : IsStable Φ N') [Module.IsTorsionFree (Robba K) (M ⧸ N)]
    [Module.IsTorsionFree (Robba K) (M ⧸ N')] (s : ℚ) : Prop :=
  letI := free_subquot (N := N) (N' := N')
  letI := finite_subquot (N := N) (N' := N')
  IsPure F (subquot Φ N N' h h') s
end Subquotients
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
variable (F) in

structure SlopeFiltration (Φ : M →ₛₗ[F.phi] M) where

  length : ℕ

  N : ℕ → Submodule (Robba K) M

  slope : ℕ → ℚ
  N_zero : N 0 = ⊥
  N_of_le : ∀ i, length ≤ i → N i = ⊤
  lt_succ : ∀ i, i < length → N i < N (i + 1)
  stable : ∀ i, IsStable Φ (N i)
  saturated : ∀ i, Module.IsTorsionFree (Robba K) (M ⧸ N i)
  pure : ∀ i, i < length →
    haveI := saturated i
    haveI := saturated (i + 1)
    IsPureSubquot F Φ (N i) (N (i + 1)) (stable i) (stable (i + 1)) (slope i)
  slope_lt : ∀ i j, i < j → j < length → slope i < slope j
namespace SlopeFiltration
variable {Φ : M →ₛₗ[F.phi] M}
end SlopeFiltration
end PhiModule
end GroundTheory.PAdicHodge


