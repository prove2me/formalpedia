-- Prove2me | Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:39:20.135804+00:00
-- url     : https://prove2.me/theorems/9409abec-0adb-49c9-aba9-4001a1a5997c
-- title:
--   Is Unit Det Of Is Orth
-- statement:
--   Definitions and structural lemmas for Is Unit Det Of Is Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsOrth.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusFrame
open NumberField Matrix Complex GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem angles_add (φ ψ : Fin (r - 1) → ℝ) (a : Fin r) : angles (φ + ψ) a = angles φ a + angles ψ a := by
  unfold angles; split_ifs <;> simp [Finset.sum_add_distrib]; ring
theorem angles_smul (c : ℝ) (φ : Fin (r - 1) → ℝ) (a : Fin r) : angles (c • φ) a = c * angles φ a := by
  unfold angles; split_ifs <;> simp [Finset.mul_sum]
def anglesL (r : ℕ) : (Fin (r - 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun φ a := angles φ a
  map_add' φ ψ := funext fun a => angles_add φ ψ a
  map_smul' c φ := funext fun a => angles_smul c φ a
theorem gram_eq (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (M : Matrix (Fin r) (Fin r) ℂ) :
    gram τ G M = Mᵀ * G.map τ * M.map (starRingEnd ℂ) := by
  ext a b
  simp only [ReciprocityTheory.ChartRestriction.G.FD.gram, hermC, ReciprocityTheory.ChartRestriction.G.FD.col, of_apply, mul_apply, transpose_apply, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem isUnit_det_of_isOrth {X : Data E r} {x : Frame X.Ψ r} (hx : IsOrth X x) (τ : X.Ψ) :
    IsUnit (mat x τ).det := by
  have h := congrArg Matrix.det (hx τ)
  rw [gram_eq, det_mul, det_mul, det_transpose, det_diagonal] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, zero_mul, zero_mul] at h
  refine (Finset.prod_ne_zero_iff.2 fun a _ => ?_) h.symm
  unfold sgn; split_ifs <;> norm_num
def frameU {X : Data E r} {x : Frame X.Ψ r} (hx : IsOrth X x) (τ : X.Ψ) : GL (Fin r) ℂ :=
  nonsingInvUnit (mat x τ) (isUnit_det_of_isOrth hx τ)
def phaseU (φ : Fin (r - 1) → ℝ) : GL (Fin r) ℂ where
  val := diagonal fun a => exp (I * (angles φ a : ℂ))
  inv := diagonal fun a => exp (-(I * (angles φ a : ℂ)))
  val_inv := by rw [diagonal_mul_diagonal]; simp [← exp_add]
  inv_val := by rw [diagonal_mul_diagonal]; simp [← exp_add]
def torusGL {X : Data E r} {x : Frame X.Ψ r} (hx : IsOrth X x) (θ : X.Ψ → Fin (r - 1) → ℝ) :
    X.Ψ → GL (Fin r) ℂ :=
  fun τ => frameU hx τ * phaseU (θ τ) * (frameU hx τ)⁻¹
def torusDerL {Ψ : Finset (E →+* ℂ)} (x : Frame Ψ r) :
    (Ψ → Fin (r - 1) → ℝ) →ₗ[ℝ] (Ψ → Fin r → Fin r → ℂ) where
  toFun θ τ a b := (mat x τ * diagonal (fun c => I * (angles (θ τ) c : ℂ)) * (mat x τ)⁻¹) a b
  map_add' θ θ' := by
    funext τ a b
    simp only [Pi.add_apply, angles_add, ofReal_add, mul_add, ← diagonal_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c θ := by
    funext τ a b
    have : (diagonal fun d => I * (angles (c • θ τ) d : ℂ)) = (c : ℂ) • diagonal fun d => I * (angles (θ τ) d : ℂ) := by
      ext i j; by_cases h : i = j <;> simp [diagonal_apply, h, angles_smul]; ring
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
def torusDer {Ψ : Finset (E →+* ℂ)} (x : Frame Ψ r) :
    (Ψ → Fin (r - 1) → ℝ) →L[ℝ] (Ψ → Fin r → Fin r → ℂ) :=
  LinearMap.toContinuousLinearMap (torusDerL x)
end GlobalTheory.TorusFrame


