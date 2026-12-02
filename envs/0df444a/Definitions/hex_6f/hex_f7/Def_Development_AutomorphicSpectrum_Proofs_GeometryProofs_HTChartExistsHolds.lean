-- Prove2me | Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:51.473595+00:00
-- url     : https://prove2.me/theorems/6ff75a42-a14a-5f94-aad4-08c7727e1452
-- title:
--   HTChart Exists Holds
-- statement:
--   Definitions and structural lemmas for HTChart Exists Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HTChartExistsHolds.lean

import Mathlib
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_4c.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalMulStatement
import Definitions.hex_25.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateLatticeBaseChangePairingStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphismStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Theorems.hex_cb.hex_19.Thm_CoverDenseAlt_val_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
def powChar {R : Type} [CommRing R] (m : ℕ) [NeZero m] (ζ : Rˣ) (hζ : ζ ^ m = 1) :
    Multiplicative (ZMod m) →* Rˣ where
  toFun k := ζ ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hζ).symm
def liftSurj {G T H : Type} [Group G] [Group T] [Group H] (π : G →* T) (hπ : Function.Surjective π)
    (f : G →* H) (hf : ∀ z, π z = 1 → f z = 1) : T →* H :=
  π.liftOfRightInverse (Function.surjInv hπ) (Function.rightInverse_surjInv hπ)
    ⟨f, fun z hz => (MonoidHom.mem_ker).2 (hf z ((MonoidHom.mem_ker).1 hz))⟩
variable {R : Type} [CommRing R] {E : Type} [Field E] [NumberField E] {N : ℕ} {T : Type} [CommGroup T]
def charOf (m : ℕ) [NeZero m] (ζ : Rˣ) (hζ : ζ ^ m = 1) (π : Multiplicative (Fin N → 𝓞 E) →* T)
    (hπ : Function.Surjective π) (hker : ∀ y, π (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = m • y')
    (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod m) (y : Fin N → 𝓞 E) : T →* Rˣ :=
  liftSurj π hπ ((powChar m ζ hζ).comp (e y).toMultiplicative) (fun z hz => by
    obtain ⟨z', hz'⟩ := (hker (Multiplicative.toAdd z)).1 hz
    have h0 : e y (Multiplicative.toAdd z) = 0 := by
      rw [hz', map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    show powChar m ζ hζ (Multiplicative.ofAdd (e y (Multiplicative.toAdd z))) = 1
    rw [h0, ofAdd_zero, map_one])
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
variable {R : Type} [CommRing R] {E : Type} [Field E] [NumberField E] {N : ℕ} {T : Type} [CommGroup T]
section chars
variable (m : ℕ) [NeZero m] (ζ : Rˣ) (hζ : ζ ^ m = 1) (π : Multiplicative (Fin N → 𝓞 E) →* T)
    (hπ : Function.Surjective π) (hker : ∀ y, π (Multiplicative.ofAdd y) = 1 ↔ ∃ y', y = m • y')
    (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod m)
def mulMap (b : 𝓞 E) : T →* T :=
  liftSurj π hπ (π.comp (DistribMulAction.toAddMonoidHom (Fin N → 𝓞 E) b).toMultiplicative) (fun z hz => by
    obtain ⟨z', hz'⟩ := (hker (Multiplicative.toAdd z)).1 hz
    show π (Multiplicative.ofAdd (b • Multiplicative.toAdd z)) = 1
    rw [hker, hz', smul_comm]
    exact ⟨_, rfl⟩)
end chars
def dualAct {L : Type} [AddCommGroup L] [Module R L] (ρ : 𝓞 E →+* Module.End R L) (σ : 𝓞 E ≃+* 𝓞 E) :
    𝓞 E →+* Module.End R (Module.Dual R L) where
  toFun a := (ρ (σ a)).dualMap
  map_one' := by ext w l; simp
  map_mul' a b := by
    rw [mul_comm a b]
    ext w l
    simp [Module.End.mul_apply]
  map_zero' := by ext w l; simp
  map_add' a b := by ext w l; simp
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx


