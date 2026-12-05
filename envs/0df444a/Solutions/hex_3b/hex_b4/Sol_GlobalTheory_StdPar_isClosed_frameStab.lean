-- Prove2me | solution 1 for GlobalTheory.StdPar.isClosed_frameStab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:59.006187+00:00
-- url     : https://prove2.me/submissions/12262f2c-334e-497c-9dd6-bca296b90a6c

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Theorems.hex_53.hex_9c.Thm_GlobalTheory_StdPar_continuous_mat
import Theorems.hex_31.hex_b8.Thm_GlobalTheory_StdPar_ring_facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}
theorem solution {k : ℕ} {C : Matrix (Fin n) (Fin k) E} {L : Matrix (Fin k) (Fin n) E} (hL : L * C = 1)
    {H : Subgroup (GL (Fin k) (AF F ⊗[F] E))} (hH : IsClosed (H : Set (GL (Fin k) (AF F ⊗[F] E)))) :
    IsClosed (frameStab σ J C H : Set (GAd σ J)) := by
  obtain ⟨_, _⟩ := ring_facts (F := F) (E := E)
  have hL' : adMat F L * adMat F C = 1 := by rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  let b : GAd σ J → Matrix (Fin k) (Fin k) (AF F ⊗[F] E) := fun g => adMat F L * ((matHom _ σ J g).1 * adMat F C)
  have hb : Continuous b := continuous_const.matrix_mul (continuous_mat.matrix_mul continuous_const)
  have : (frameStab σ J C H : Set (GAd σ J)) = {g | (matHom _ σ J g).1 * adMat F C = adMat F C * b g} ∩
      (fun g => (b g, MulOpposite.op (b g⁻¹))) ⁻¹' (Units.embedProduct _ '' H) := Set.ext fun g => by
    refine ⟨fun ⟨B, hB, e⟩ => ?_, fun ⟨h1, B, hB, e⟩ => ⟨B, hB, h1.trans (congrArg _ (congrArg Prod.fst e).symm)⟩⟩
    have h1 : b g = B := (congrArg (adMat F L * ·) e).trans (by rw [← Matrix.mul_assoc, hL', Matrix.one_mul])
    have h2 : b g⁻¹ = B⁻¹.1 := by
      have : adMat F C = (matHom _ σ J g).1 * (adMat F C * B⁻¹.1) := by
        rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      simp only [b]
      rw [this, ← Matrix.mul_assoc (Units.val _), map_inv, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc, hL', Matrix.one_mul]
    exact ⟨e.trans (by rw [h1]), B, hB, by simp only [h1, h2]; rfl⟩
  rw [this]
  exact (isClosed_eq (continuous_mat.matrix_mul continuous_const) (continuous_const.matrix_mul hb)).inter
    ((Units.isClosedEmbedding_embedProduct.isClosedMap _ hH).preimage
      (hb.prodMk (MulOpposite.continuous_op.comp (hb.comp continuous_inv))))
