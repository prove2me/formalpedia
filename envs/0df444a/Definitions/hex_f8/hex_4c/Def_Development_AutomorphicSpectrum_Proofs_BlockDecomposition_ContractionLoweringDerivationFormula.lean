-- Prove2me | Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:26:52.532085+00:00
-- url     : https://prove2.me/theorems/f84cd28c-5ef1-4b8f-ab6f-0970744908a7
-- title:
--   Contraction Lowering Derivation Formula
-- statement:
--   Definitions and structural lemmas for Contraction Lowering Derivation Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
section Forms
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
def form (l l' : Module.Dual R V) : Module.Dual R (⋀[R]^2 V) :=
  exteriorPower.pairingDual R V 2 (exteriorPower.ιMulti R 2 ![l, l'])
def alt {N : Type} [AddCommGroup N] [Module R N] (f : V →ₗ[R] V →ₗ[R] N)
    (h : ∀ x, f x x = 0) : V [⋀^Fin 2]→ₗ[R] N where
  toFun v := f (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    show f (v 0) (v 1) = 0
    rw [h01]
    exact h _
end Forms
section Iter
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
noncomputable def iter (L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)) (c : H 2) :
    (s : List (H 1)) → H (s.length + 2)
  | [] => c
  | x :: xs => L (xs.length + 2) x (iter L c xs)
variable {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
def M {J : Type} (L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)) (b : J → H 1) (T : Set J) (n : ℕ) :
    Submodule R (H (n + 1)) :=
  Submodule.span R {w | ∃ i ∈ T, ∃ z : H n, w = L n (b i) z}
end Iter
section Basis
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
  {g : ℕ}
end Basis
end GlobalTheory.CompanionTheory.HopfC.Wedge


