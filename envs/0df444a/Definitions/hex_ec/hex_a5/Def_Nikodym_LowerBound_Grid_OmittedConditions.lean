-- Prove2me | Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
-- name    : Nikodym_LowerBound_Grid_OmittedConditions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T17:39:07.582442+00:00
-- url     : https://prove2.me/theorems/eca5bcdd-0970-4aeb-a1fa-abcc73bcbadb
-- title:
--   Omitted Conditions
-- statement:
--   Definitions and structural lemmas for Omitted Conditions, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
section Omitted
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
omit [Fintype F] in
/-- Blueprint G04: the `K`-linear map `V_I(T) → ∏_{x ∉ B₀} Q_{I, ι x}(r)` sending the class of a
polynomial of total degree at most `T` to its jets at the grid points outside `B₀`. -/
noncomputable def omittedJetsLinearMap :
    restrictionSpace I T →ₗ[K] ∀ x : {x : Fin d → F // x ∉ B₀}, JetSpace I (liftPt x.1) r :=
  (LinearMap.pi fun x : {x : Fin d → F // x ∉ B₀} ↦ LinearMap.proj x.1) ∘ₗ
    gridJetsLinearMap I r ∘ₗ (restrictionSpace I T).subtype
variable [DecidableEq (Fin d → F)]
omit [DecidableEq (Fin d → F)]
end Omitted
end Nikodym.LowerBound


