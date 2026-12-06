-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.dg_arch
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:42.716715+00:00
-- url     : https://prove2.me/submissions/d502b88c-e6ef-4ba7-a4ba-b63f5bd5762a

import Definitions.hex_26.hex_bf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_GramInvSmul
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_da.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IncMInvmul
import Theorems.hex_9c.hex_6a.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dgU_inv_val
import Theorems.hex_3d.hex_71.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dgU_val
import Theorems.hex_32.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_diag_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
theorem solution (r : (AE F E)ˣ) (π : AE F E →+* ℂ) (hri : ‖π (r : AE F E)‖ = 1)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) (hX : X.map π * (X.map π)ᴴ = 1) :
    ((dgU r).1 * X * ((dgU r)⁻¹).1).map π * (((dgU r).1 * X * ((dgU r)⁻¹).1).map π)ᴴ = 1 := by
  have h0 : π (r : AE F E) ≠ 0 := by
    intro h; rw [h, norm_zero] at hri; exact zero_ne_one hri
  have h2 : star (π (r : AE F E)) * π (r : AE F E) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hri]; simp
  have hinv : π ((r⁻¹ : (AE F E)ˣ) : AE F E) = star (π (r : AE F E)) := by
    have h1 : π (r : AE F E) * π ((r⁻¹ : (AE F E)ˣ) : AE F E) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    exact mul_left_cancel₀ h0 (h1.trans (by rw [mul_comm]; exact h2.symm))
  have e : ((dgU r).1 * X * ((dgU r)⁻¹).1).map π =
      Matrix.diagonal (fun i => π (dgv (r : AE F E) i)) * X.map π * Matrix.diagonal (star fun i => π (dgv (r : AE F E) i)) := by
    rw [Matrix.map_mul, Matrix.map_mul, dgU_val, dgU_inv_val, Matrix.diagonal_map (map_zero π),
      Matrix.diagonal_map (map_zero π)]
    congr 2
    funext i
    rcases i with i | i
    · simp only [dgv, Sum.elim_inl, Pi.star_apply, hinv]
    · simp [dgv]
  rw [e]
  refine diag_unitary _ (fun i => ?_) _ hX
  rcases i with i | i
  · exact h2
  · simp [dgv]
