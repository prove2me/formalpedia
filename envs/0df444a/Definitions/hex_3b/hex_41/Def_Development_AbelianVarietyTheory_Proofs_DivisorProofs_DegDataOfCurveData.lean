-- Prove2me | Definitions.hex_3b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataOfCurveData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataOfCurveData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:50:29.672529+00:00
-- url     : https://prove2.me/theorems/3b41297f-0c5e-503e-9dae-1c5ee6988375
-- title:
--   Deg Data Of Curve Data
-- statement:
--   Definitions and structural lemmas for Deg Data Of Curve Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegDataOfCurveData.lean

import Mathlib
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrobeniusTwistEigen
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Definitions.hex_67.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BddAboveSubDegsOfJointlyMono
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
namespace GlobalTheory.CurveSemiAbelianConjecture
def CurveData {T : Type} [Fintype T] {N : ℕ} (q : ℕ) [Fact q.Prime] (j : ℕ) (r : T → Fin N → ℝ) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k q)
    (C : Scheme.{0}) (_ : Algebra k Γ(C, ⊤)) (_ : IsIntegral C), IsSmoothProjCurve k C ∧
  ∃ (ι : Type) (_ : Fintype ι) (φ : Equiv.Perm ι) (c : ι → ι) (L H : ι → C.Modules) (rL rH : ι → ℕ)
    (M HH : C.Modules) (g : ℕ) (te : T → ι),
    Function.Involutive c ∧ (∀ σ, IsVB (L σ) (rL σ)) ∧ (∀ σ, IsVB (H σ) (rH σ)) ∧
    (∀ σ, IsExtension (dual (L (c σ))) (H σ) (L σ)) ∧
    (∀ σ, IsExtension (frobTwist q k (L σ)) (H (φ σ)) (frobTwist q k (dual (L (c σ))))) ∧
    IsVB M g ∧ IsVB HH (2 * g) ∧ IsExtension (dual M) HH M ∧ (∃ v : frobTwist q k M ⟶ HH, Mono v) ∧
    Nonempty (M ≅ ∐ L) ∧ Function.Injective te ∧ (∀ σ, σ ∈ Set.range te ↔ c σ ∉ Set.range te) ∧
    (∀ τ, PowerSumSmul.psum r τ j = (deg k (L (c (te τ))) : ℝ)) ∧
    (∀ τ, PowerSumSmul.psum r τ N = (deg k (L (c (te τ))) : ℝ) - deg k (L (te τ))) ∧
    (∀ τ (m : ℕ), 1 ≤ m → m ≤ j → m < N →
      ∃ (S : C.Modules) (i : S ⟶ M), IsCohSub i ∧ PowerSumSmul.psum r τ m ≤ (deg k S : ℝ)) ∧
    (∀ τ (m : ℕ), j < m → m < N →
      ∃ (S : C.Modules) (i : S ⟶ M), IsCohSub i ∧
        PowerSumSmul.psum r τ m ≤ (deg k (L (c (te τ))) : ℝ) - deg k (L (te τ)) + deg k S)
end GlobalTheory.CurveSemiAbelianConjecture


