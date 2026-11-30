-- Prove2me | Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:26.899329+00:00
-- url     : https://prove2.me/theorems/b7374399-f38b-50fb-88d4-15d296f0bed8
-- title:
--   Unipotent Integral Preserves Lattice
-- statement:
--   Definitions and structural lemmas for Unipotent Integral Preserves Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/UnipotentIntegralPreservesLattice.lean

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def fr (D : Formalism.BasicNotions.D7) (x : (Fin D.R.rS → (VS D).V) × (VS D).V) : Fin (D.R.rS + 1) → (VS D).V :=
  Fin.snoc (α := fun _ => (VS D).V) x.1 x.2
def act (D : Formalism.BasicNotions.D7) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (x : (Fin D.R.rS → (VS D).V) × (VS D).V) :
    (Fin D.R.rS → (VS D).V) × (VS D).V :=
  (fun a => n (x.1 a), n x.2)
def Good (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (Z : MatZ D) (x : (Fin D.R.rS → (VS D).V) × (VS D).V) : Prop :=
  (∀ b, fr D x b ∈ Λ) ∧ (∀ a b, brS (VS D) (fr D x b) (F0.fvec a) = Z a b) ∧
  (∀ a b, (VS D).hT (fr D x a) (fr D x b) =
    if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then -T' else 0)
def pW (D : Formalism.BasicNotions.D7) (v : (VS D).V) : (VS D).V :=
  v - ∑ a, (VS D).hT (D.sp.hypF a) v • D.sp.hypE a - ∑ a, (VS D).hT (D.sp.hypE a) v • D.sp.hypF a
    + ((VS D).hT D.sp.zm v / (D.sp.T : D.host.E)) • D.sp.zm
def pWf (D : Formalism.BasicNotions.D7) (x : (Fin D.R.rS → (VS D).V) × (VS D).V) : Fin (D.R.rS + 1) → (VS D).V :=
  fun b => pW D (fr D x b)
def alM (D : Formalism.BasicNotions.D7) (x : (Fin D.R.rS → (VS D).V) × (VS D).V) :
    Matrix (Fin D.R.rS) (Fin (D.R.rS + 1)) D.host.E :=
  fun a b => (VS D).hT (D.sp.hypF a) (fr D x b)
def betaZ (D : Formalism.BasicNotions.D7) (Z : MatZ D) : Matrix (Fin D.R.rS) (Fin (D.R.rS + 1)) D.host.E :=
  Z.submatrix Fin.castSucc id
def RankG : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (T T' : D.host.E) (Z : MatZ D), GZ T T' Z ≠ 0 →
    ∃ R : Matrix (Fin (D.R.rS + 1)) (Fin D.R.rS) D.host.E, betaZ D Z * R = 1
def FixedOK (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    Prop :=
  Submodule.IsLattice D.host.E Λ ∧ Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ ∧ F0.e = D.sp.hypE ∧ (∀ a, F0.e a ∈ Λ) ∧
    ∃ c : D.host.E, c ≠ 0 ∧ F0.z = c • D.sp.zm
def GoodEZ : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (Z : MatZ D), ∀ F' ∈ EZ T' F0 Λ Z, Good D T' F0 Λ Z (F'.fl.e, F'.fl.z)
def Stage1 : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), FixedOK D F0 Λ → ∀ (Z : MatZ D)
    (R : Matrix (Fin (D.R.rS + 1)) (Fin D.R.rS) D.host.E), betaZ D Z * R = 1 →
    ∃ Wf : Set (Fin (D.R.rS + 1) → (VS D).V), Wf.Finite ∧
      ∀ x, Good D T' F0 Λ Z x → ∃ n ∈ N0 F0 Λ, pWf D (act D n x) ∈ Wf
def Stage2 : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), FixedOK D F0 Λ → ∀ (Z : MatZ D)
    (R : Matrix (Fin (D.R.rS + 1)) (Fin D.R.rS) D.host.E), betaZ D Z * R = 1 →
    ∀ Wf : Set (Fin (D.R.rS + 1) → (VS D).V), Wf.Finite →
    ∃ Af : Set (Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E), Af.Finite ∧
      ∀ x, Good D T' F0 Λ Z x → pWf D x ∈ Wf →
        ∃ n ∈ N0 F0 Λ, pWf D (act D n x) = pWf D x ∧ alM D (act D n x) * R ∈ Af
def FinK : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V), FixedOK D F0 Λ → ∀ (Z : MatZ D)
    (R : Matrix (Fin (D.R.rS + 1)) (Fin D.R.rS) D.host.E), betaZ D Z * R = 1 →
    ∀ (Wf : Set (Fin (D.R.rS + 1) → (VS D).V)) (Af : Set (Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E)),
      Wf.Finite → Af.Finite →
      {x | Good D T' F0 Λ Z x ∧ pWf D x ∈ Wf ∧ alM D x * R ∈ Af}.Finite
end PI.UnitaryGroupMassFormula.CntFormula


