-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.rep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:58.190504+00:00
-- url     : https://prove2.me/submissions/169c96ba-6913-4bc5-97c3-ecb4dd477e12

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_24.hex_0d.Thm_Formalism_FourierDecayAlt_P_NFx3_interp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (X : ActualOps k r z z' π π') (a b : Fin 2) (m : ℕ) (ℓ : Module.End ℂ (RadSp k r z z' π π'))
    (A' : ℕ → (Mx k r → (Wq →L[ℂ] Wp)) → Mx k r → (Wq →L[ℂ] Wp))
    (hpt : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' → ∀ Y : ℂ,
      tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g =
        Y ^ m • ((ℓ Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g +
          ∑ j ∈ Finset.range m, Y ^ j • A' j ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g) :
    ∃ C : ℕ → Module.End ℂ (RadSp k r z z' π π'),
      ∀ Y, X.t Y a b = Y ^ m • ℓ + ∑ j ∈ Finset.range m, Y ^ j • C j := by
  classical
  have hpw : ∀ (Y : ℂ) (Φ : RadSp k r z z' π π'),
      (RadSp k r z z' π π').subtype ((X.t Y a b - Y ^ m • ℓ) Φ) = ∑ j ∈ Finset.range m, Y ^ j •
        (fun c g => if (c, g) ∈ DomR k r z z' then A' j ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g else 0 :
          Fn k r (Wq →L[ℂ] Wp)) := by
    intro Y Φ
    funext c g
    simp only [Submodule.subtype_apply, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub,
      Submodule.coe_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
    by_cases hx : (c, g) ∈ DomR k r z z'
    · have e : ((X.t Y a b Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
          tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g := X.t_apply Y a b Φ (c, g) hx
      simp only [if_pos hx]
      rw [e, hpt Φ c g hx Y]
      abel
    · simp only [if_neg hx, smul_zero, Finset.sum_const_zero]
      rw [(X.t Y a b Φ).2.1 (c, g) hx, (ℓ Φ).2.1 (c, g) hx, smul_zero, sub_zero]
  obtain ⟨C, hC⟩ := interp (RadSp k r z z' π π').subtype Subtype.val_injective (fun Y => X.t Y a b - Y ^ m • ℓ) m
    (fun j Φ => fun c g => if (c, g) ∈ DomR k r z z' then A' j ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g else 0) hpw
  refine ⟨C, fun Y => ?_⟩
  rw [← hC Y]
  abel
end Formalism.FourierDecayAlt.P.NFx3
