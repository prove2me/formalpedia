-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.valuation_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:50:27.293753+00:00
-- url     : https://prove2.me/submissions/b5dabf04-2538-4bdd-ac73-0abf3adc22aa

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) : v.valuation L (unif v : L) = WithZero.exp (-1 : ℤ) := by
  have h : Valued.v (((unif v : Lˣ) : L) : v.adicCompletion L) = WithZero.exp (-1 : ℤ) := unif_spec v
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
end GlobalTheory.Mem.Chr.DetGroupModel
