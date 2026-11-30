-- Prove2me | solution 1 for Formalism.MainNotions.LnkBr.dvd_discr_iff_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:48.769506+00:00
-- url     : https://prove2.me/submissions/3be3adaa-ae5d-42e1-b0a3-a5028f21b97b

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LnkBr
open Formalism.MainNotions.ZetaZeroFreeRegion
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.LnkBr
theorem _root_.solution (p : ℕ) (hp : p.Prime) :
    ((p : ℤ) ∣ discr D.host.E) ↔ 1 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 D.host.E) := by
  have : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hne := Ideal.ramificationIdxIn_ne_zero (B := 𝓞 D.host.E) (D.host.E ≃ₐ[ℚ] D.host.E)
    (p := Ideal.span {(p : ℤ)})
  rw [← not_iff_not, NumberField.not_dvd_discr_iff_isUnramifiedIn D.host.E (𝓞 D.host.E) hpZ,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro H
    obtain ⟨P, hP⟩ := (inferInstance : Nonempty (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 D.host.E)))
    have := hP.1; have := hP.2
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P (D.host.E ≃ₐ[ℚ] D.host.E),
      H P hP.2]
    omega
  · intro H P _ hlo
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P
      (D.host.E ≃ₐ[ℚ] D.host.E)] at H hne
    omega
end Formalism.MainNotions.LnkBr
