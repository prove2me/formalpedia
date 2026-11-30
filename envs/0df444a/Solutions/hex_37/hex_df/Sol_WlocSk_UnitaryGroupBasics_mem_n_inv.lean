-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.mem_n_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:50.770696+00:00
-- url     : https://prove2.me/submissions/71d3e396-97ce-4cee-82c5-22fef6db0ba5

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Theorems.hex_ca.hex_30.Thm_WlocSk_UnitaryGroupBasics_nset_iff
import Theorems.hex_2c.hex_3f.Thm_WlocSk_UnitaryGroupBasics_col_of_left_inv
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_f6.hex_b7.Thm_WlocSk_UnitaryGroupBasics_uh_inv
import Theorems.hex_55.hex_a3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_of_left_inv
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}
namespace WlocSk.UnitaryGroupBasics
theorem _root_.solution {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ Nset k r) : g⁻¹ ∈ Nset k r := by
  rw [nset_iff] at *
  exact ⟨uh_inv hg.1, col_of_left_inv hg.2 (Matrix.nonsing_inv_mul _ (isUnit_of_uh hg.1))⟩
end WlocSk.UnitaryGroupBasics
