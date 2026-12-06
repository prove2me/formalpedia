-- Prove2me | solution 2 for GlobalTheory.MomT.ThShape.loc_index_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:44:34.202458+00:00
-- url     : https://prove2.me/submissions/d33980a2-e76b-4540-a9b3-4ed65cae147e

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Theorems.hex_d8.hex_e8.Thm_GlobalTheory_MomT_ThShape_mem_loc_self
import Theorems.hex_79.hex_66.Thm_GlobalTheory_MomT_ThShape_loc_le_sup
import Theorems.hex_d9.hex_7e.Thm_GlobalTheory_MomT_ThShape_exists_smul_le
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_T_per_relIndex_ne_zero_and_mem_locP_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.ThShape
theorem _root_.solution (hFG : A.AA.FG) (hAA : A.AA ≠ ⊥) {N L : Submodule (𝓞 X.E) (Sp X.E a)}
    {N' L' : Submodule (𝓞 X.E) (Sp X.E b)} (hN : IsSdLat N) (hN' : IsSdLat N') (hL : IsSdLat L) (hL' : IsSdLat L')
    (P : HeightOneSpectrum (𝓞 X.E)) :
    (localization₂ P.asIdeal (per A L L')).toAddSubgroup.relIndex (localization₂ P.asIdeal (per A N N')).toAddSubgroup ≠ 0 := by
  obtain ⟨h1, -, h3, -⟩ := GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b N N' hFG hAA hN hN'
  obtain ⟨r, hr, h⟩ := exists_smul_le h1 (GlobalTheory.T.per_relIndex_ne_zero_and_mem_locP_iff X A a b L L' hFG hAA hL hL').2.1
  intro h0
  have h4 := AddSubgroup.relIndex_eq_zero_of_le_right (loc_le_sup P hr h) h0
  rw [AddSubgroup.relIndex_sup_left] at h4
  refine h3 r hr (AddSubgroup.relIndex_eq_zero_of_le_left ?_ h4)
  rintro _ ⟨m, hm, rfl⟩
  exact mem_loc_self P (h m hm)
end GlobalTheory.MomT.ThShape
