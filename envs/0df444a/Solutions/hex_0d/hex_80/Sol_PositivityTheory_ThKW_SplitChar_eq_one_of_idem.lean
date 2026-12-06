-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.eq_one_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:31:23.704249+00:00
-- url     : https://prove2.me/submissions/f5def1cb-2564-43ea-9f4c-6196527886ab

import Mathlib
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_22.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_DoubledTargetWeilTransportRestrictFirstFactorImp
import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Theorems.hex_b9.hex_85.Thm_PositivityTheory_ThKW_SplitChar_eq_one_of_finset
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_finset
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_SplitReps_idem_eq_sum
import Theorems.hex_6c.hex_0f.Thm_PositivityTheory_ThKW_SplitChar_idem_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitIdem
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {c : E ≃ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
local notation "σ" => (c : E →ₐ[F] E)
variable {ν : GAF (c : E →ₐ[F] E) J →* Circle}
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution (hcm : IsCMExt F E σ) (hs : ∀ e, IsSplitIdemF σ e → ∀ g, SuppAtF σ e J g → ν g = 1) (e : Af F)
    (h1 : e * e = e) (h2 : {v | e v ≠ 0}.Finite) (h3 : ∀ v, e v ≠ 0 → SplitPl c v) (g : GAF σ J)
    (hg : fj E e • (mtF σ J g - 1) = mtF σ J g - 1) : ν g = 1 := by
  refine eq_one_of_finset hcm hs h2.toFinset (fun v hv => h3 v (h2.mem_toFinset.1 hv)) g ?_
  rw [← map_sum, ← idem_eq_sum e h1 h2.toFinset (fun v => h2.mem_toFinset), hg]
end PositivityTheory.ThKW.SplitChar
