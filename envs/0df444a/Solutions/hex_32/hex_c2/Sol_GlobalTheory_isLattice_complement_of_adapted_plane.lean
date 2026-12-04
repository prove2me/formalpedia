-- Prove2me | solution 1 for GlobalTheory.isLattice_complement_of_adapted_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:32:54.010882+00:00
-- url     : https://prove2.me/submissions/106bae45-c540-47b9-8fb5-d6ae91025254

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_04.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrix
import Definitions.hex_df.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLattice
import Theorems.hex_d2.hex_cc.Thm_GlobalTheory_isLattice_comap_mulVecLin_of_leftInverse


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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (i₀ i₁ r s : ℕ),
    W.IsSkew σ B r s → H.IsAdapted σ B W W₁ i₀ i₁ → ∀ P : Matrix (Fin n₁) (Fin n) E, P * H.ι = 1 → W₁.L.IsLattice E := by
  intro F E _ _ _ _ _ σ B _ n n₁ W W₁ H i₀ i₁ r s hW hH P hP
  have hL : W₁.L = W.L.comap ((Matrix.mulVecLin H.ι).restrictScalars (𝓞 E)) := by
    ext u
    rw [hH.low u]
    rfl
  rw [hL]
  exact isLattice_comap_mulVecLin_of_leftInverse E n n₁ W.L H.ι P hP hW.lat
end GlobalTheory
