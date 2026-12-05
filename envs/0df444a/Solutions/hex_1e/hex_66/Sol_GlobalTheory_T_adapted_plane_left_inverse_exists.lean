-- Prove2me | solution 1 for GlobalTheory.T.adapted_plane_left_inverse_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:03.611216+00:00
-- url     : https://prove2.me/submissions/689e1ece-4bf8-4320-9617-fc2554ba2c22

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExists
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExistsStatement
import Theorems.hex_7e.hex_65.Thm_GlobalTheory_plane_iota_leftInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∃ P : Matrix (Fin n₁) (Fin n) E, P * H.ι = 1 := by
  first | exact @GlobalTheory.plane_iota_leftInverse | exact GlobalTheory.plane_iota_leftInverse | (intros; apply GlobalTheory.plane_iota_leftInverse <;> assumption)
