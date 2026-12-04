-- Prove2me | solution 1 for GlobalTheory.AdTh.SourceBasis.cplxO_cplxO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:17:32.725233+00:00
-- url     : https://prove2.me/submissions/b77ce5df-ee07-4b7c-92ed-7b3a6fef9297

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SourceBasis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
local notation "dR" => Formalism.IndefR.Datum.dRho (heisO ψ S T) θ
namespace GlobalTheory.AdTh.SourceBasis
theorem _root_.solution {m n : ℕ} {s : Matrix (Fin m) (Fin m) ℂ} (hs : s * s = 1) (x : Matrix (Fin m) (Fin n) ℂ) :
    cplxO 1 s (cplxO 1 s x) = -x := by
  unfold cplxO
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hs, Matrix.one_mul, I_mul_I,
    neg_one_smul]
end GlobalTheory.AdTh.SourceBasis
