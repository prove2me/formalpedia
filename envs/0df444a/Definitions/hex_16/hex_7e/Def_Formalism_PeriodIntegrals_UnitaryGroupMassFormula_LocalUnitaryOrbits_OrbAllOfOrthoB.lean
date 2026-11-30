-- Prove2me | Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:43.536125+00:00
-- url     : https://prove2.me/theorems/167edc0b-01ea-4e25-a55c-3c552d3f8284
-- title:
--   Orb All Of Ortho B
-- statement:
--   Definitions and structural lemmas for Orb All Of Ortho B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
section Glue
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
def IsOBas (Z : Fin n → Fin n → Fv F v ⊗[F] E) : Prop :=
  ∀ x, x ∈ latLoc (E := E) v Λ ↔
    ∃ c : Fin n → Fv F v ⊗[F] E, (∀ i, c i ∈ OEv (E := E) v) ∧ x = ∑ i, c i • Z i
def eSp {a : ℕ} (h : a ≤ n) : Fin a ⊕ Fin (n - a) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))
def gT {a : ℕ} (h : a ≤ n) (T : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) :
    Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
  Matrix.reindex (eSp h) (eSp h) (Matrix.fromBlocks T 0 0 1)
def ExtOrth (a : ℕ) (Y : TupV (E := E) v n a) : Prop :=
  ∀ h : a ≤ n, GoodY σ J ψ v Λ a Y → ∀ X ∈ LamT v Λ a,
    gramR (Fv F v) σ J X = gramR (Fv F v) σ J Y →
    ∃ Z : Fin n → Fin n → Fv F v ⊗[F] E, IsOBas v Λ Z ∧ (∀ i, Z (eSp h (Sum.inl i)) = X i) ∧
      gramR (Fv F v) σ J Z = gT v h (gramR (Fv F v) σ J Y)
def colM (Z : Fin n → Fin n → Fv F v ⊗[F] E) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
  fun i p => Z p i
end Glue
section Ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
def PerpL {a : ℕ} (X : TupV (E := E) v n a) : Set (Fin n → Fv F v ⊗[F] E) :=
  {w | w ∈ latLoc (E := E) v Λ ∧ ∀ i, hR (Fv F v) σ J (X i) w = 0}
def OrthoB (a : ℕ) (Y : TupV (E := E) v n a) : Prop :=
  ∀ _ : a ≤ n, GoodY σ J ψ v Λ a Y → ∀ X ∈ LamT v Λ a,
    gramR (Fv F v) σ J X = gramR (Fv F v) σ J Y →
    ∃ e : Fin (n - a) → Fin n → Fv F v ⊗[F] E, (∀ j, e j ∈ PerpL σ J v Λ X) ∧
      (∀ i j, hR (Fv F v) σ J (e j) (X i) = 0) ∧ gramR (Fv F v) σ J e = 1 ∧
      ∀ w ∈ PerpL σ J v Λ X, ∃ d : Fin (n - a) → Fv F v ⊗[F] E, (∀ j, d j ∈ OEv (E := E) v) ∧
        w = ∑ j, d j • e j
def OSub : Prop :=
  (1 : Fv F v ⊗[F] E) ∈ OEv (E := E) v ∧ ∀ x ∈ OEv (E := E) v, ∀ y ∈ OEv (E := E) v, x * y ∈ OEv (E := E) v
def OSmul : Prop :=
  (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) →
    ∀ c ∈ OEv (E := E) v, ∀ x ∈ latLoc (E := E) v Λ, c • x ∈ latLoc (E := E) v Λ
theorem oev_add {x y : Fv F v ⊗[F] E} (hx : x ∈ OEv (E := E) v) (hy : y ∈ OEv (E := E) v) :
    x + y ∈ OEv (E := E) v := Submodule.add_mem _ hx hy
theorem oev_zero : (0 : Fv F v ⊗[F] E) ∈ OEv (E := E) v := Submodule.zero_mem _
theorem oev_neg {x : Fv F v ⊗[F] E} (hx : x ∈ OEv (E := E) v) : -x ∈ OEv (E := E) v := Submodule.neg_mem _ hx
def oRing (hS : OSub (E := E) v) : Subring (Fv F v ⊗[F] E) where
  carrier := OEv (E := E) v
  mul_mem' := fun hx hy => hS.2 _ hx _ hy
  one_mem' := hS.1
  add_mem' := fun hx hy => oev_add v hx hy
  zero_mem' := oev_zero v
  neg_mem' := fun hx => oev_neg v hx
end Ext
end PI.OmLocU.Orb


