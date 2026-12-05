-- Prove2me | solution 1 for GlobalTheory.StdPar.isExponent_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:06.564888+00:00
-- url     : https://prove2.me/submissions/5457d388-c08f-40f2-acbf-f784189de671

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Theorems.hex_21.hex_28.Thm_GlobalTheory_SiegelSet_exists_isTorusElt
import Theorems.hex_98.hex_6d.Thm_GlobalTheory_StdPar_expChar_negRho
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
theorem solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) :
    IsExponent σ J X Y S (fun _ => 1) (negRho n r) := by
  exact let ⟨a, ha⟩ := exists_isTorusElt h hJ hW (t := fun i => Real.exp (stepSum S 0 i)) fun _ => Real.exp_ne_zero _
  ⟨_, Submodule.subset_span ⟨0, a, ha, rfl⟩, one_ne_zero, fun _ _ _ _ => by rw [expChar_negRho, one_mul]⟩
