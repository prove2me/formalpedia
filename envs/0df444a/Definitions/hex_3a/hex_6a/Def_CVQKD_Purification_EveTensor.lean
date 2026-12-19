-- Prove2me | Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
-- name    : CVQKD_Purification_EveTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:45.751805+00:00
-- url     : https://prove2.me/theorems/3a6ac73a-c666-5c98-9296-5a183059a8c2
-- title:
--   CVQKD definitions for Purification / EveTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.EveTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The completed Fock tensor an arbitrary Hilbert space, realized by Hilbert-valued square-summable occupation coordinates. Specifically, it provides `EveSpace`, `eveProduct`, `eveProductBilinear`, `eveProduct_apply`, `eveProduct_inner`, `eveProduct_single`, `eveTensorIsometry`, `eveTensorLinear`, `eveTensorLinear_inner`, `eveTensorLinear_tmul`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.EveTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/EveTensor.lean#L13-L85

import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Mathlib.Analysis.Normed.Operator.Extend

/-! The completed Fock tensor an arbitrary Hilbert space, realized by
Hilbert-valued square-summable occupation coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev EveSpace (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

def eveProduct (x : lp (fun _ : ι => ℂ) 2) (e : E) : EveSpace ι E := by
  refine ⟨fun i => x i • e, memℓp_gen ?_⟩
  have hx : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  simpa [norm_smul, mul_pow] using hx.mul_right (‖e‖ ^ 2)

omit [CompleteSpace E] in
@[simp] theorem eveProduct_apply (x : lp (fun _ : ι => ℂ) 2) (e : E) (i : ι) :
    eveProduct x e i = x i • e := rfl

omit [CompleteSpace E] in
theorem eveProduct_inner (x y : lp (fun _ : ι => ℂ) 2) (e f : E) :
    inner ℂ (eveProduct x e) (eveProduct y f) = inner ℂ x y * inner ℂ e f := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum x y, ← tsum_mul_right]
  apply tsum_congr
  intro i
  simp only [eveProduct_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

def eveProductBilinear : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] E →ₗ[ℂ] EveSpace ι E where
  toFun x :=
    { toFun := eveProduct x
      map_add' e f := by apply lp.ext; funext i; simp [smul_add]
      map_smul' c e := by apply lp.ext; funext i; simp [smul_smul, mul_comm] }
  map_add' x y := by ext e i; simp [add_smul]
  map_smul' c x := by ext e i; simp [smul_smul]

def eveTensorLinear : (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) →ₗ[ℂ] EveSpace ι E :=
  TensorProduct.lift eveProductBilinear

omit [CompleteSpace E] in
@[simp] theorem eveTensorLinear_tmul (x : lp (fun _ : ι => ℂ) 2) (e : E) :
    eveTensorLinear (x ⊗ₜ[ℂ] e) = eveProduct x e := rfl

omit [CompleteSpace E] in
theorem eveTensorLinear_inner (x y : lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) :
    inner ℂ (eveTensorLinear x) (eveTensorLinear y) = inner ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x e =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul y f => simp [eveProduct_inner]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

def eveTensorIsometry : (lp (fun _ : ι => ℂ) 2 ⊗[ℂ] E) →ₗᵢ[ℂ] EveSpace ι E :=
  eveTensorLinear.isometryOfInner eveTensorLinear_inner

omit [CompleteSpace E] in
theorem eveProduct_single [DecidableEq ι] (i : ι) (e : E) :
    eveProduct (lp.single 2 i (1 : ℂ)) e = lp.single 2 i e := by
  apply lp.ext
  funext j
  simp only [eveProduct_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

omit [CompleteSpace E] in
/-- The algebraic tensor embeds densely and isometrically into this complete
Hilbert space, so it is a faithful completed tensor realization. -/
theorem eveTensor_denseRange : DenseRange (eveTensorLinear (ι := ι) (E := E)) := by
  classical
  change Dense (LinearMap.range (eveTensorLinear (ι := ι) (E := E)) : Set (EveSpace ι E))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro x _
  refine mem_closure_of_tendsto (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) x)
    (Filter.Eventually.of_forall ?_)
  intro s
  exact Submodule.sum_mem _ (fun i _ => ⟨lp.single 2 i (1 : ℂ) ⊗ₜ[ℂ] x i,
    (eveTensorLinear_tmul _ _).trans (eveProduct_single i (x i))⟩)

end CVQKD.Purification


