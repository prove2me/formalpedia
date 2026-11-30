-- Prove2me | solution 1 for ThreeSum.LightStageLookup.program_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:52:21.292482+00:00
-- url     : https://prove2.me/submissions/315324c9-51d8-453e-8151-3244750b6af2

import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_2f.hex_f8.Def_Submission_ThreeSum_LightBoxStages
import Definitions.hex_0d.hex_06.Def_Submission_ThreeSum_LightDownsetAddress
import Definitions.hex_4d.hex_b4.Def_Submission_ThreeSum_LightStageLookup
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Theorems.hex_83.hex_35.Thm_ThreeSum_LightStageLookup_program_procs
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Theorems.hex_ae.hex_76.Thm_ThreeSum_LightBoxStages_program_procs
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Theorems.hex_bb.hex_9f.Thm_ThreeSum_LightDownsetAddress_program_procs
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_5d.hex_8b.Thm_ThreeSum_LightDownsetSize_program_procs
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Theorems.hex_ce.hex_6c.Thm_ThreeSum_LightSubsetSetup_program_procs
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Theorems.hex_6c.hex_ca.Thm_ThreeSum_LightZetaCell_program_procs
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Theorems.hex_20.hex_73.Thm_ThreeSum_LightZetaPass_program_procs
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Theorems.hex_41.hex_98.Thm_ThreeSum_LightZetaStages_program_procs


set_option autoImplicit false
open ThreeSum ThreeSum.LightStageLookup
open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightStageLookup
theorem _root_.solution {μ : ℕ → ℤ} {L cut base j work d : ℕ}
    (S : Finset (Fin L)) (value : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ cut) (hj : j ≤ L)
    (hread : μ (readAddr cut base j S) = value) (hd : d+L+5 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,S.card,subsetMask S,j,base,work] μ (time L)
      (fun r μ' => r = value ∧ Kept μ μ' work) :=
  meets rfl rfl rfl program_procs rfl S value hw hcut hdata hspace hword hS hj hread hd
end ThreeSum.LightStageLookup
