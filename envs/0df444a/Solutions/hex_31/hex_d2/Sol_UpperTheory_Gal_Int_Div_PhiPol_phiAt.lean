-- Prove2me | solution 1 for UpperTheory.Gal.Int.Div.PhiPol.phiAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:59.379352+00:00
-- url     : https://prove2.me/submissions/4c274717-a730-4611-874a-ef5befe65ad4

import Mathlib
import Definitions.hex_bf.hex_57.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DivisionOfDeterminantCharacter
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_ee.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_RowDefOfOdd
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_d6.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_StGalW
import Definitions.hex_c1.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_InsideRefl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Div
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] {a dd : ℕ}
variable [IsCMField E]
namespace UpperTheory.Gal.Int.Div
namespace PhiPol
theorem _root_.solution {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin a) (Qbar l)} {w : HeightOneSpectrum (𝓞 E)} {B : Multiset ℂˣ}
    (h : PhiPol ι r w B) : PhiAt ι r w B := by
  intro P AI hT A hA O _ _ _ Bw hj σ n
  unfold GlobalTheory.CongPhi.phiSum
  rw [h P AI hT A hA O Bw hj σ]
end PhiPol
end UpperTheory.Gal.Int.Div
