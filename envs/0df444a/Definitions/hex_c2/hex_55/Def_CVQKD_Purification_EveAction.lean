-- Prove2me | Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
-- name    : CVQKD_Purification_EveAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:31.006438+00:00
-- url     : https://prove2.me/theorems/c25533ed-db21-548c-9455-417a88252730
-- title:
--   CVQKD definitions for Purification / EveAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.EveAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `eveABAction`, `eveABAction_product`, `eveUnitary`, `eveUnitary_product` (4 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.EveAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/EveAction.lean#L11-L35

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A physical unitary tensor identity, extended from the dense algebraic tensor. -/
def eveUnitary (V : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2) :
    EveSpace ι E ≃ₗᵢ[ℂ] EveSpace ι E :=
  let T := TensorProduct.congrIsometry V (LinearIsometryEquiv.refl ℂ E)
  T.toLinearEquiv.extendOfIsometry eveTensorLinear eveTensorLinear
    eveTensor_denseRange eveTensor_denseRange (fun x => by
      change ‖eveTensorIsometry (T x)‖ = ‖eveTensorIsometry x‖
      simp)

theorem eveUnitary_product
    (V : lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2)
    (x : lp (fun _ : ι => ℂ) 2) (e : E) :
    eveUnitary V (eveProduct x e) = eveProduct (V x) e := by
  change eveUnitary V (eveTensorLinear (x ⊗ₜ[ℂ] e)) = _
  rw [eveUnitary, LinearEquiv.extendOfIsometry_eq]
  rfl

def eveABAction (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n) :
    EveSpace (Occupation (ABModes n)) E ≃ₗᵢ[ℂ] EveSpace (Occupation (ABModes n)) E :=
  eveUnitary (abAction n U)

theorem eveABAction_product (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (x : Space (ABModes n)) (e : E) :
    eveABAction n U (eveProduct x e) = eveProduct (abAction n U x) e :=
  eveUnitary_product _ x e

end CVQKD.Purification


