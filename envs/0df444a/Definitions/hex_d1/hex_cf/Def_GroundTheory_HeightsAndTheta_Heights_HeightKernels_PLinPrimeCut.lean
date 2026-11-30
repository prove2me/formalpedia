-- Prove2me | Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:31.760142+00:00
-- url     : https://prove2.me/theorems/d1cfe707-bbfc-452d-ac04-8868d4760ac6
-- title:
--   PLin Prime Cut
-- statement:
--   Definitions and structural lemmas for PLin Prime Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
def ellForm {m : ℕ} (M : T → Fin m → k) (c : T) : MvPolynomial (Option (Fin m)) k :=
  ∑ j, C (M c j) * X (some j)
def cutForms {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) : T → Fin (n + 1) → k :=
  fun t j => M t (j₀.succAbove j) - M t j₀ * (M c (j₀.succAbove j) / M c j₀)
def subst {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) :
    MvPolynomial (Option (Fin (n + 2))) k →ₐ[k] MvPolynomial (Option (Fin (n + 1))) k :=
  aeval fun o => o.elim (X none) fun j =>
    Fin.insertNth (α := fun _ => MvPolynomial (Option (Fin (n + 1))) k) j₀
      (-∑ j', C (M c (j₀.succAbove j') / M c j₀) * X (some j')) (fun j' => X (some j')) j
def liftBack {n : ℕ} (j₀ : Fin (n + 2)) :
    MvPolynomial (Option (Fin (n + 1))) k →ₐ[k] MvPolynomial (Option (Fin (n + 2))) k :=
  rename (Option.map j₀.succAbove)
end LinearPrimeSection
end
end GroundTheory.Heights₂.Heights


