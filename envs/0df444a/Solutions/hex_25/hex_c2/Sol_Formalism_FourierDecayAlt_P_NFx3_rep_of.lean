-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.rep_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T22:58:43.03417+00:00
-- url     : https://prove2.me/submissions/f1386556-32de-444d-98ea-7828aa4b1690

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

theorem solution (X : ActualOps k r z z' π π') (a b : Fin 2) (m : ℕ) (ℓ : Module.End ℂ (RadSp k r z z' π π'))
    (A' : ℕ → (Mx k r → (Wq →L[ℂ] Wp)) → Mx k r → (Wq →L[ℂ] Wp))
    (hpt : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' → ∀ Y : ℂ,
      tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g =
        Y ^ m • ((ℓ Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g +
          ∑ j ∈ Finset.range m, Y ^ j • A' j ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g) :
    ∃ C : ℕ → Module.End ℂ (RadSp k r z z' π π'),
      ∀ Y, X.t Y a b = Y ^ m • ℓ + ∑ j ∈ Finset.range m, Y ^ j • C j := by
--EXTRA--
  classical
  let e := (RadSp k r z z' π π').subtype
  have he : Function.Injective e := Submodule.injective_subtype _
  let F : ℂ → Module.End ℂ (RadSp k r z z' π π') := fun Y => X.t Y a b - Y ^ m • ℓ
  let cc : ℕ → RadSp k r z z' π π' → Fn k r (Wq →L[ℂ] Wp) := fun j v c g =>
    if (c, g) ∈ DomR k r z z' then A' j ((v : Fn k r (Wq →L[ℂ] Wp)) c) g else 0
  have h : ∀ Y v, e (F Y v) = ∑ j ∈ Finset.range m, Y ^ j • cc j v := by
    intro Y v
    funext c g
    simp only [e, F, cc, Submodule.subtype_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    by_cases hD : (c, g) ∈ DomR k r z z'
    · rw [X.t_apply _ _ _ _ _ hD, hpt v c g hD Y]
      simp [hD]
    · rw [(X.t Y a b v).2.1 (c, g) hD, (ℓ v).2.1 (c, g) hD]
      simp [hD]
  obtain ⟨C, hC⟩ := Formalism.FourierDecayAlt.P.NFx3.interp e he F m cc h
  exact ⟨C, fun Y => by rw [← hC Y]; simp [F]⟩

