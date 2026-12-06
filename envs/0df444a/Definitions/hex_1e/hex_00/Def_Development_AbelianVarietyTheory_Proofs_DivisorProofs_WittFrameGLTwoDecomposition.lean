-- Prove2me | Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:42:13.403488+00:00
-- url     : https://prove2.me/theorems/1e00224d-748a-5a9c-8a9c-28d9a88857a4
-- title:
--   Witt Frame GLTwo Decomposition
-- statement:
--   Definitions and structural lemmas for Witt Frame GLTwo Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameGLTwoDecomposition.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.GLTwo
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) in

def IsHypPlane {n n₁ : ℕ} (H : Plane E n n₁) (Y : Spc F E n) (Y₁ : Spc F E n₁) : Prop :=
  n = n₁ + 2 ∧ form σ Y.J H.x H.x = 0 ∧ form σ Y.J H.y H.y = 0 ∧ form σ Y.J H.x H.y = 1 ∧
    (∀ u, form σ Y.J (H.ι *ᵥ u) H.x = 0 ∧ form σ Y.J (H.ι *ᵥ u) H.y = 0) ∧ H.ιᵀ * Y.J * H.ι.map σ = Y₁.J
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def IsDiagAt (X Y : Matrix (Fin n) (Fin r) E) (i : Fin r) (t : (AE F E)ˣ) (g : GAd σ J) : Prop :=
  (matHom _ σ J g).1 *ᵥ (fun k => adMat F X k i) = t.1 • (fun k => adMat F X k i) ∧
    (matHom _ σ J g).1 *ᵥ (fun k => adMat F Y k i) = cA σ (t⁻¹).1 • (fun k => adMat F Y k i) ∧
    ∀ z ∈ colPerp σ J X {i} ⊓ colPerp σ J Y {i}, (matHom _ σ J g).1 *ᵥ z = z
def WittFrameGLTwoDecomposition : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E) (h1 : 1 < r), IsWittFrame σ J X Y →
    ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K → ∀ φ : GAd σ J → ℂ, IsAut σ J K φ →
    (∀ S : Finset (Fin r), ¬ (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → IsCuspComp σ J X Y S K φ 0) →
    ∀ (τ : ∀ w : InfinitePlace F, EmbOver E w) (χa χb : Chr F E) (ma mb : InfinitePlace F → ℤ),
      HasExp τ χa ma → HasExp τ χb mb → (∃ w, ma w ≠ mb w) →
    ∀ za0 za1 zb1 : ℝ, za0 < zb1 + 1 →
    ∀ c0 : GAd σ J → ℂ, IsConstAlong σ J X {⟨0, by omega⟩} φ c0 →
      (∀ t g, IsDiagAt σ J X Y ⟨0, by omega⟩ t g → ∀ x,
        c0 (g * x) = (χa t : ℂ) * (((absE F E t : ℝ) ^ za0 : ℝ) : ℂ) * c0 x) →
    ∀ c01 : GAd σ J → ℂ, IsConstAlong σ J X {⟨0, by omega⟩, ⟨1, h1⟩} φ c01 →
    ∀ (x : GAd σ J) (A B : ℂ), (∀ t g, IsDiagAt σ J X Y ⟨1, h1⟩ t g →
        c01 (g * x) = A * ((χa t : ℂ) * (((absE F E t : ℝ) ^ za1 : ℝ) : ℂ)) +
          B * ((χb t : ℂ) * (((absE F E t : ℝ) ^ zb1 : ℝ) : ℂ))) → B = 0
end GlobalTheory.ThK.GLTwo
end


