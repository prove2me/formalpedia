-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.pm_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:12.800588+00:00
-- url     : https://prove2.me/submissions/7fdb8bda-eaf0-4ce9-9b7f-c3ae84eb8713

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_add
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
import Theorems.hex_7e.hex_2c.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_add
import Theorems.hex_64.hex_f4.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_const
import Theorems.hex_f8.hex_c6.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mono
import Theorems.hex_ab.hex_fd.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mul
import Theorems.hex_f0.hex_cc.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace S7
variable {k r : ℕ}
private theorem isPolyDeg_linear_combination {a : ℕ} (c : Fin (2 * r + k + 1) → ℂ) (f : Mat k r → Fin (2 * r + k + 1) → ℂ)
    (hf : ∀ j, U.IsPolyDeg a (fun g => f g j)) :
    U.IsPolyDeg a (fun g => ∑ j ∈ Finset.univ, c j * f g j) :=
  pd_sum _ fun j _ => pd_mono (by omega) (pd_mul (pd_const (c j) 0) (hf j))
end S7
namespace S7
end S7
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
end

set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (v : Mat k r → Fin (2 * r + k + 1) → ℂ) {a : ℕ}
    (hv : ∀ j, U.IsPolyDeg a (fun g => v g j)) (i : Fin (2 * r + k + 1)) :
    U.IsPolyDeg a (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.prW k r z (v g) i) := by
  have hw : ∀ j, U.IsPolyDeg a (fun g => PI.UnitaryGroupMassFormula.GsFr.wbPart k r (v g) j) := by
    intro j
    by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
    · simpa [PI.UnitaryGroupMassFormula.GsFr.wbPart, hj] using hv j
    · simpa [PI.UnitaryGroupMassFormula.GsFr.wbPart, hj] using (pd_const (N := 2 * r + k + 1) (0 : ℂ) a)
  have hfun : (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.prW k r z (v g) i) = fun g =>
      PI.UnitaryGroupMassFormula.GsFr.wbPart k r (v g) i +
        (∑ j ∈ Finset.univ, star (z j) * ∑ l ∈ Finset.univ, Hpk k r j l * PI.UnitaryGroupMassFormula.GsFr.wbPart k r (v g) l) *
          ((Tz k r z : ℂ)⁻¹ * z i) := by
    funext g
    show PI.UnitaryGroupMassFormula.GsFr.wbPart k r (v g) i +
      herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.wbPart k r (v g)) z / (Tz k r z : ℂ) * z i = _
    rw [div_eq_mul_inv, mul_assoc]
    rfl
  rw [hfun]
  exact pd_add (hw i) (pd_mono (by omega)
    (pd_mul (isPolyDeg_linear_combination (fun j => star (z j)) _ fun j => isPolyDeg_linear_combination _ _ hw) (pd_const _ 0)))
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
