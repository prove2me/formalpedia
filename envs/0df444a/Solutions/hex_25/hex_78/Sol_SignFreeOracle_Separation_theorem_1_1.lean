-- Prove2me | solution 1 for SignFreeOracle.Separation.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:08.511065+00:00
-- url     : https://prove2.me/submissions/d388ef93-dfff-4b51-bd48-43bf956bcc03

import Theorems.hex_b2.hex_b0.Thm_SignFreeOracle_Separation_Diag_ma_subset_stoqma
import Theorems.hex_21.hex_62.Thm_SignFreeOracle_Separation_Diag_graphLang_mem_stoqma
import Theorems.hex_a4.hex_be.Thm_SignFreeOracle_Separation_Diag_graphLang_not_mem_ma

set_option autoImplicit false

open SignFreeOracle.Separation SignFreeOracle.Separation.Diag

theorem solution : ∃ O : QAdvFew.PoQOracle.Oracle, MA O ⊂ StoqMA O := by
  obtain ⟨Gs, πs, h⟩ := graphLang_not_mem_ma
  refine ⟨joinedOracle Gs πs, ?_⟩
  rw [Set.ssubset_def]
  exact ⟨ma_subset_stoqma Gs πs, fun hsub => h (hsub (graphLang_mem_stoqma Gs πs))⟩
