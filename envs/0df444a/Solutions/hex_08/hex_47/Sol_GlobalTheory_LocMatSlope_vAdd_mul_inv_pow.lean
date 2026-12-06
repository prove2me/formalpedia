-- Prove2me | solution 1 for GlobalTheory.LocMatSlope.vAdd_mul_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:04:31.043588+00:00
-- url     : https://prove2.me/submissions/8ec0f458-da6a-408d-ae0e-d9e924d4ca8f

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeOfLocalMatrixFamily
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVectorStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Definitions.hex_24.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeSqLeOfNoShortVector
import Definitions.hex_97.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFramesStatement
import Definitions.hex_fa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSlopeSqLocalMatricesEqDeterminants
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocMatSlope
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LocMatSlope
theorem _root_.solution {P : HeightOneSpectrum (𝓞 K)} {s : 𝓞 K} (hs : s ∉ P.asIdeal) (x : K) (n : ℕ) :
    vAdd P (x * ((s : K) ^ n)⁻¹) = vAdd P x := by
  have h1 : P.valuation K (s : K) = 1 := by
    rw [show ((s : K)) = algebraMap (𝓞 K) K s from rfl, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact hs
  unfold vAdd
  rw [map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, mul_one]
end GlobalTheory.LocMatSlope
