-- Prove2me | Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- name    : Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:28.15305+00:00
-- url     : https://prove2.me/theorems/e0ea8691-81a1-57dc-9c71-529927389375
-- title:
--   Decoration Stabilizer Trivial Unipotent
-- statement:
--   Definitions and structural lemmas for Decoration Stabilizer Trivial Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open Module
section Lat
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
theorem gmap_one (N : Submodule O V) : HermitianLatticesTheory.gmap (1 : V ≃ₗ[E] V) N = N := by
  ext x; simp [HermitianLatticesTheory.gmap]
theorem gmap_mul (a b : V ≃ₗ[E] V) (N : Submodule O V) :
    HermitianLatticesTheory.gmap (a * b) N = HermitianLatticesTheory.gmap a (HermitianLatticesTheory.gmap b N) := by
  ext x; simp [HermitianLatticesTheory.gmap]
def autLat (N : Submodule O V) : Subgroup (V ≃ₗ[E] V) where
  carrier := {γ | HermitianLatticesTheory.gmap γ N = N}
  one_mem' := gmap_one N
  mul_mem' := by
    intro a b ha hb
    have ha' : HermitianLatticesTheory.gmap a N = N := ha
    have hb' : HermitianLatticesTheory.gmap b N = N := hb
    show HermitianLatticesTheory.gmap (a * b) N = N
    rw [gmap_mul, hb', ha']
  inv_mem' := by
    intro a ha
    have ha' : HermitianLatticesTheory.gmap a N = N := ha
    show HermitianLatticesTheory.gmap a⁻¹ N = N
    calc HermitianLatticesTheory.gmap a⁻¹ N = HermitianLatticesTheory.gmap a⁻¹ (HermitianLatticesTheory.gmap a N) := by rw [ha']
      _ = N := by rw [← gmap_mul, inv_mul_cancel, gmap_one]
theorem autLat_apply {N : Submodule O V} {γ : V ≃ₗ[E] V} (h : γ ∈ autLat N) {x : V}
    (hx : x ∈ N) : γ x ∈ N := by
  have h' : HermitianLatticesTheory.gmap γ N = N := h
  rw [← h']
  exact Submodule.mem_map_of_mem hx
def princLev (w : Ideal O) (N : Submodule O V) : Subgroup (V ≃ₗ[E] V) where
  carrier := {γ | γ ∈ autLat N ∧ ∀ x ∈ N, γ x - x ∈ w • N}
  one_mem' := ⟨one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun x hx => ?_⟩
    have : (a * b) x - x = (a (b x) - b x) + (b x - x) := by
      simp
    rw [this]
    exact add_mem (ha' _ (autLat_apply hb hx)) (hb' x hx)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun x hx => ?_⟩
    have hy : a⁻¹ x ∈ N := autLat_apply (inv_mem ha) hx
    have : a⁻¹ x - x = -(a (a⁻¹ x) - a⁻¹ x) := by
      have : a (a⁻¹ x) = x := by
        change (a * a⁻¹) x = x
        simp
      rw [this]; abel
    rw [this]
    exact neg_mem (ha' _ hy)
def UnipMod (w : Ideal O) (N : Submodule O V) (γ : V ≃ₗ[E] V) : Prop :=
  γ ∈ autLat N ∧ ∃ r : ℕ, ∀ x ∈ N, ((((γ : V →ₗ[E] V) : Module.End E V) - 1) ^ r) x ∈ w • N
def stabEnd (N : Submodule O V) : Subring (Module.End E V) where
  carrier := {B | ∀ x ∈ N, B x ∈ N}
  mul_mem' := fun ha hb x hx => ha _ (hb x hx)
  one_mem' := fun _ hx => hx
  add_mem' := fun ha hb x hx => N.add_mem (ha x hx) (hb x hx)
  zero_mem' := fun _ _ => N.zero_mem
  neg_mem' := fun ha x hx => N.neg_mem (ha x hx)
def MapsI (N : Submodule O V) (I : Ideal O) (X : Module.End E V) : Prop :=
  ∀ x ∈ N, X x ∈ I • N
structure IsFrameMod (w : Ideal O) (N : Submodule O V) {n : ℕ} (be : V → Fin n → O ⧸ w) :
    Prop where
  add : ∀ x ∈ N, ∀ y ∈ N, be (x + y) = be x + be y
  smul : ∀ (c : O), ∀ x ∈ N, be (c • x) = Ideal.Quotient.mk w c • be x
  ker : ∀ x ∈ N, be x = 0 → x ∈ w • N
  onto : ∀ v : Fin n → O ⧸ w, ∃ x ∈ N, be x = v
def levOf {w : Ideal O} (N : Submodule O V) {n : ℕ} (be : V → Fin n → O ⧸ w)
    (H : Subgroup (GL (Fin n) (O ⧸ w))) : Subgroup (V ≃ₗ[E] V) where
  carrier := {γ | γ ∈ autLat N ∧ ∃ h ∈ H, ∀ x ∈ N,
    be (γ x) = (h : Matrix (Fin n) (Fin n) (O ⧸ w)).mulVec (be x)}
  one_mem' := ⟨one_mem _, 1, one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, h, hh, hah⟩ ⟨hb, k, hk, hbk⟩
    refine ⟨mul_mem ha hb, h * k, mul_mem hh hk, fun x hx => ?_⟩
    change be (a (b x)) = _
    rw [hah _ (autLat_apply hb hx), hbk x hx, Matrix.mulVec_mulVec]
    rfl
  inv_mem' := by
    rintro a ⟨ha, h, hh, hah⟩
    refine ⟨inv_mem ha, h⁻¹, inv_mem hh, fun x hx => ?_⟩
    have hy : a⁻¹ x ∈ N := autLat_apply (inv_mem ha) hx
    have e : a (a⁻¹ x) = x := by
      change (a * a⁻¹) x = x
      simp
    have := hah _ hy
    rw [e] at this
    rw [this, Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
    simp
def IsUpperUni {k : Type} [CommRing k] {n : ℕ} (h : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j, j < i → h i j = 0) ∧ ∀ i, h i i = 1
end Lat
section NF
variable {O E V : Type} [CommRing O] [Field E] [NumberField E] [Algebra O E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module O V] [IsScalarTower O E V]
end NF
section Checks
end Checks
section Definite
open NumberField
variable {E V : Type} [Field E] [NumberField E] [StarRing E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
end Definite
section DecoInst
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end DecoInst
section BaseInst
open NumberField IsDedekindDomain
end BaseInst
end Formalism.L2.Col


