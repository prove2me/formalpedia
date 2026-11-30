-- Prove2me | solution 1 for Formalism.L2.Col.mti_ssB_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:59:38.171449+00:00
-- url     : https://prove2.me/submissions/83e41bf0-21d2-4b0a-b0d8-be17bdd96123

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
import Theorems.hex_93.hex_3b.Thm_Formalism_L2_Col_mti_dualWeyl_of_map
import Theorems.hex_cc.hex_71.Thm_Formalism_L2_Col_mti_map_bidet
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ν : Fin n → ℕ) (m : Formalism.GradedWeylDivisibility.ssIdx n n ν) :
    ∃ P ∈ Formalism.GradedWeylDivisibility.dualWeyl K n n ν, map s P = ssB K' ν m := by
  obtain ⟨-, -, Kk, sz, hsz, I, -, -, hb⟩ := (Formalism.GradedWeylDivisibility.sSBasis K' n n ν).choose_spec.2 m
  have hb' : ssB K' ν m = Formalism.GradedWeylDivisibility.bideterminant K' sz hsz I := hb
  refine ⟨Formalism.GradedWeylDivisibility.bideterminant K sz hsz I, mti_dualWeyl_of_map s ν ?_, by rw [mti_map_bidet, hb']⟩
  rw [mti_map_bidet, ← hb']
  have hsp := (Formalism.GradedWeylDivisibility.sSBasis K' n n ν).choose_spec.1.2.1
  show (Formalism.GradedWeylDivisibility.sSBasis K' n n ν).choose m ∈ Formalism.GradedWeylDivisibility.dualWeyl K' n n ν
  rw [← hsp]
  exact Submodule.subset_span ⟨m, rfl⟩
end Formalism.L2.Col
