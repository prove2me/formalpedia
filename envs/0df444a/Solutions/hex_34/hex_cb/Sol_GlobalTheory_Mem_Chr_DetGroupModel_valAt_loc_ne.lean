-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.valAt_loc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:19.681462+00:00
-- url     : https://prove2.me/submissions/8a8c62f3-7adf-4e2f-be89-8e9416073a09

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_89.hex_98.Thm_GlobalTheory_Mem_Chr_DetGroupModel_loc_ne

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
theorem _root_.solution {v w : HeightOneSpectrum (𝓞 L)} (h : w ≠ v) (x : (v.adicCompletion L)ˣ) :
    valAt w (localIdele L v x) = 1 := by
  show Valued.v (((localIdele L v _ : Ideles L) : AdeleRing (𝓞 L) L).2 w) = _
  rw [loc_ne h, map_one]
end GlobalTheory.Mem.Chr.DetGroupModel
