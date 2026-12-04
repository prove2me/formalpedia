-- Prove2me | solution 1 for Formalism.L2.Ker.lowerNorm_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:19.940123+00:00
-- url     : https://prove2.me/submissions/c3215f92-35d4-4f15-a5b1-49bf3cd4576b

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_fe.hex_77.Thm_Formalism_L2_Ker_lowerNorm_le
import Theorems.hex_ff.hex_4a.Thm_Formalism_L2_Ker_lowerNormConst_eq_exp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
namespace Formalism.L2.Ker
theorem _root_.solution {coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
      MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)}
    {gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ}
    (h : LowerTieAt D u coM gP) (w : D.what₂.places.Pl) (φ : Fn D u D.R.m) (hφ : φ ∈ (D.fm u).Fi D.R.m)
    (hpos : 0 < ((D.fm u).ipP (Pt D u φ) (Pt D u φ)).re) :
    Real.log ((D.fm u).ipP (Pt D u φ) (Pt D u φ)).re ≤
      (∑ τ, (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℝ) * Real.log ((D.mem u).A.T : ℝ) +
        (2 * Real.log |((cBr (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) : ℤ) : ℝ)| +
          Real.log (kapBr ℝ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))))) + Real.log (valNormAt D u φ) := by
  have hI : (D.fm u).SgInterlace := by obtain ⟨-, P, -, -, -⟩ := h; exact P.interlace
  have hle := lowerNorm_le h w φ hφ
  have hK : 0 < lowerNormConst D u := by rw [lowerNormConst_eq_exp hI]; exact Real.exp_pos _
  have hv : 0 < valNormAt D u φ := by
    by_contra hn
    have h2 : lowerNormConst D u * valNormAt D u φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.mp hn)
    linarith
  calc Real.log ((D.fm u).ipP (Pt D u φ) (Pt D u φ)).re ≤ Real.log (lowerNormConst D u * valNormAt D u φ) :=
        Real.log_le_log hpos hle
    _ = _ := by rw [Real.log_mul hK.ne' hv.ne', lowerNormConst_eq_exp hI, Real.log_exp]
end Formalism.L2.Ker
