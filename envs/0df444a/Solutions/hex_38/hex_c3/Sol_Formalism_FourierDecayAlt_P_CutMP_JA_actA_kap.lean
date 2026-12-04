-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.actA_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:42:28.788849+00:00
-- url     : https://prove2.me/submissions/44bc666b-9517-4399-8bbe-1e924527e19f

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (κ : M.Ty P → ℂ) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (MA.kap P (MA.DQ P) κ) f = fun ρ => κ ρ • f ρ := by
  funext ρ
  show ∑ π', ((MA.kap P (MA.DQ P) κ) ρ π').1 (f π') = κ ρ • f ρ
  rw [Finset.sum_eq_single ρ (fun π' _ h => ?_) (fun h => absurd (Finset.mem_univ ρ) h)]
  · show ((Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (κ π)) ρ ρ).1 (f ρ) = κ ρ • f ρ
    rw [Matrix.diagonal_apply_eq]
    rfl
  · show ((Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (κ π)) ρ π').1 (f π') = 0
    rw [Matrix.diagonal_apply_ne _ (Ne.symm h)]
    rfl
end Formalism.FourierDecayAlt.P.CutMP.JA
