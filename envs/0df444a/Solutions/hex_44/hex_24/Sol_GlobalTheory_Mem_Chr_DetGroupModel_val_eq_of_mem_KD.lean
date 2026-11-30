-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.val_eq_of_mem_KD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:43.149688+00:00
-- url     : https://prove2.me/submissions/e836ae5a-ff21-485d-a36e-abd16da54d70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_8a.hex_58.Thm_GlobalTheory_Mem_Chr_DetGroupModel_conj_F
import Theorems.hex_80.hex_2d.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valAt_locF
import Theorems.hex_16.hex_8d.Thm_GlobalTheory_Mem_Chr_DetGroupModel_under_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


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
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution {w w' : HeightOneSpectrum (𝓞 H.E)} (h : ConjPl H.conj.toRingEquiv w w') {a : Ideles H.E}
    (ha : a ∈ KD H) : valAt w a = valAt w' a := by
  have : KD H ≤ MonoidHom.eqLocus (valAt w) (valAt w') := by
    refine (Subgroup.closure_le _).2 ?_
    rintro b (hb | ⟨v, k, rfl⟩)
    · exact (hb.1 w).trans (hb.1 w').symm
    · show valAt w _ = valAt w' _
      rw [valAt_locF, valAt_locF, under_eq H h]
      split_ifs
      · rw [← h, show H.conj.toRingEquiv ((k : H.F) : H.E) = ((k : H.F) : H.E) from conj_F H _]
      · rfl
  exact this ha
end GlobalTheory.Mem.Chr.DetGroupModel
