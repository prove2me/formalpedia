-- Prove2me | Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:10:03.839263+00:00
-- url     : https://prove2.me/theorems/6823c832-3ef9-5a39-a4ff-1d7e161ba572
-- title:
--   Isotropic Subspace Eq Primed
-- statement:
--   Definitions and structural lemmas for Isotropic Subspace Eq Primed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/IsotropicSubspaceEqPrimed.lean

import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section defs
variable (k r : ℕ)
def Xsp : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) := Submodule.span ℂ (Set.range fun a : Fin r => bvec (eI k r a))
def Wsp (z : Fin (2 * r + k + 1) → ℂ) : Set (Fin (2 * r + k + 1) → ℂ) :=
  {v | inWb k r v ∧ herm (Hpk k r) v z = 0}
def wbPart (v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  fun i => if r ≤ i.val ∧ i.val ≤ r + k then v i else 0
def prW (z v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  wbPart k r v + (herm (Hpk k r) (wbPart k r v) z / (Tz k r z : ℂ)) • z
def xcof (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) : Fin (2 * r + k + 1) → ℂ :=
  ∑ b, (Zhat k r z z' g).adjugate b (Fin.last r) • (g *ᵥ fvec k r z' b)
def xcofL (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) : Fin (2 * r + k + 1) → ℂ :=
  ∑ a, star ((Zhat k r z z' g).adjugate (Fin.last r) a) • fvec k r z a
def omW (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) : Fin (2 * r + k + 1) → ℂ := prW k r z (xcof k r z z' g)
def omW' (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) : Fin (2 * r + k + 1) → ℂ :=
  prW k r z' (g⁻¹ *ᵥ xcofL k r z z' g)
end defs
structure GfBaseD (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) where
  nu : Fin (2 * r + k + 1) → ℂ
  nu' : Fin (2 * r + k + 1) → ℂ
  U0 : Set (Fin (2 * r + k + 1) → ℂ)
  nu_mem : nu ∈ Wsp k r z
  nu_unit : herm (Hpk k r) nu nu = 1
  nu'_mem : nu' ∈ Wsp k r z'
  nu'_unit : herm (Hpk k r) nu' nu' = 1
  isotropic_subspace_eq : ∀ u, u ∈ U0 ↔ u ∈ Wsp k r z ∧ herm (Hpk k r) u nu = 0
  isotropic_subspace_eq_primed : ∀ u, u ∈ U0 ↔ u ∈ Wsp k r z' ∧ herm (Hpk k r) u nu' = 0
def gfSig {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} (D0 : GfBaseD k r z z') : Set (B.Mat k r) :=
  {y | y ∈ B.GV k r ∧ 0 < Gf k r z z' y ∧
    (∃ t : ℝ, 0 < t ∧ omW k r z z' y = (t : ℂ) • D0.nu) ∧ (∃ t : ℝ, 0 < t ∧ omW' k r z z' y = (t : ℂ) • D0.nu') ∧
    ∀ u ∈ D0.U0, ∃ v ∈ Xsp k r, ∃ v' ∈ Xsp k r, y *ᵥ (u + v') = u + v}
def GfBase : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    Nonempty (GfBaseD k r z z')
def GfSat : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ D0 : GfBaseD k r z z', ∀ y ∈ gfSig D0, ∀ n ∈ Nset k r, ∀ n' ∈ Nset k r, n * y * n' ∈ gfSig D0
def GfStab : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ D0 : GfBaseD k r z z', ∀ y ∈ gfSig D0, ∀ α ∈ UWset k r z, ∀ β ∈ UWset k r z',
      α * y * β ∈ gfSig D0 → Rel z z' y (α * y * β)
def GfLocal : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → 1 ≤ r → C2.StdZ k r z → C2.StdZ k r z' →
    ∀ D0 : GfBaseD k r z z', ∀ g₀ ∈ B.GV k r, 0 < Gf k r z z' g₀ →
      ∃ (O : Set (B.Mat k r)) (Fl : B.Mat k r → B.Mat k r × B.Mat k r),
        IsOpen O ∧ g₀ ∈ O ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Fl O ∧
        ∀ g ∈ O, g ∈ B.GV k r → 0 < Gf k r z z' g →
          (Fl g).1 ∈ UWset k r z ∧ (Fl g).2 ∈ UWset k r z' ∧ (Fl g).1 * g * (Fl g).2 ∈ gfSig D0
end PI.UnitaryGroupMassFormula.GsFr


