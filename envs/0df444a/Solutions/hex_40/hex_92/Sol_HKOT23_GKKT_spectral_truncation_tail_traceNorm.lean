-- Prove2me | solution 1 for HKOT23.GKKT.spectral_truncation_tail_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:37:04.530561+00:00
-- url     : https://prove2.me/submissions/8585910c-b885-4bc3-adbf-61872569a8c5

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm

theorem unitary_column_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (i : I) :
    (∑ j, Complex.normSq (U j i))=1 := by
  have he := unitary_born_sum U hU (ket i) (by simp [ket])
  simpa [ket, Matrix.mulVec, dotProduct] using he













end HKOT23.PureTomography

end
section
set_option autoImplicit false

namespace HKOT23





theorem columnProjector_trace {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    Matrix.trace (columnProjector V j) = 1 := by
  have h := PureTomography.unitary_column_sum V hV j
  have he : Matrix.trace (columnProjector V j) =
      ((∑ i, Complex.normSq (V i j) : ℝ) : ℂ) := by
    simp only [columnProjector, Matrix.trace, Matrix.vecMulVec, Matrix.of_apply,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    congr 1
    ext i
    exact mul_comm _ _
  rw [he,h]
  norm_num







end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

/-- Keeping one entry of a spectral diagonal is a scaled column projector. -/
theorem spectral_single_eq_column {d : ℕ} (W : Matrix.unitaryGroup (Fin d) ℂ)
    (i : Fin d) (c : ℝ) :
    Unitary.conjStarAlgAut ℂ _ W (Matrix.diagonal (Pi.single i (c:ℂ))) =
      c • HKOT23.columnProjector W.val i := by
  classical
  ext a b
  simp [Unitary.conjStarAlgAut_apply,Matrix.mul_apply,Matrix.diagonal,Matrix.conjTranspose_apply,
    HKOT23.columnProjector,Matrix.vecMulVec,Pi.single_apply,Complex.real_smul]
  <;> ring

/-- Removing one spectral component of a positive matrix leaves a positive
residual. This is the source's rank-one truncation operation. -/
theorem spectral_truncation_residual_posSemidef {d : ℕ}
    (W : Matrix.unitaryGroup (Fin d) ℂ) (values : Fin d → ℝ)
    (hvalues : ∀ j, 0 ≤ values j) (i : Fin d) :
    (Unitary.conjStarAlgAut ℂ _ W (Matrix.diagonal (fun j => (values j:ℂ)))-
      values i • HKOT23.columnProjector W.val i).PosSemidef := by
  rw [← spectral_single_eq_column,← map_sub,Matrix.diagonal_sub]
  have hd : (Matrix.diagonal (fun j => (values j:ℂ)-(Pi.single i (values i:ℂ) : Fin d → ℂ) j)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    by_cases hj : j=i
    · subst j; simp
    · simpa [Pi.single_apply,hj] using (show (0:ℂ) ≤ (values j:ℂ) by exact_mod_cast hvalues j)
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same W.val



end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem traceNorm_of_posSemidef {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A.PosSemidef) : WildeQIT.traceNorm A = A.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hA.isHermitian.eq,CFC.sqrt_mul_self A hA.nonneg]















end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1) (i : Fin d) :
    WildeQIT.traceNorm (σ-hσ.isHermitian.eigenvalues i •
      HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i)=
        1-hσ.isHermitian.eigenvalues i := by
  have hp : (σ-hσ.isHermitian.eigenvalues i •
      HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i).PosSemidef := by
    have hr := HKOT23.GKKT.spectral_truncation_residual_posSemidef hσ.isHermitian.eigenvectorUnitary
      hσ.isHermitian.eigenvalues (hσ.eigenvalues_nonneg) i
    have he : Unitary.conjStarAlgAut ℂ _ hσ.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (fun j => (hσ.isHermitian.eigenvalues j:ℂ)))=σ :=
      hσ.isHermitian.spectral_theorem.symm
    rw [he] at hr
    exact hr
  rw [HKOT23.GKKT.traceNorm_of_posSemidef _ hp,Matrix.trace_sub,Matrix.trace_smul,htrace,
    HKOT23.columnProjector_trace _ hσ.isHermitian.eigenvectorUnitary.property i]
  simp [Complex.real_smul]
