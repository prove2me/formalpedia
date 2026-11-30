-- Prove2me | solution 1 for Formalism.L2.Th1.F2.lattice_ideal_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:09:05.790303+00:00
-- url     : https://prove2.me/submissions/5758e165-6225-4b85-95bf-01608d8952ff

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Theorems.hex_bc.hex_37.Thm_Formalism_L2_Th1_F2_is_lattice_closure_holds
import Theorems.hex_89.hex_b7.Thm_Formalism_L2_Th1_F2_is_lattice_smul_holds
import Theorems.hex_f5.hex_59.Thm_Formalism_L2_Th1_F2_latI_hasCM
import Theorems.hex_09.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_exists_latI_basis
import Theorems.hex_37.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_latI_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
namespace Formalism.L2.Th1.F2
theorem _root_.solution : LatILat := by
  intro K _ _ d _ hd4 x hx hK φ 𝔞 δ h𝔞 hδ
  refine ⟨?_, latI_hasCM K d hd4 x hx φ 𝔞 δ⟩
  obtain ⟨a, b, h, hl, -⟩ := exists_latI_basis K d hd4 x hx hK φ 𝔞 h𝔞
  rw [latI_eq_smul, hl]
  exact is_lattice_smul_holds _ δ hδ (is_lattice_closure_holds a b h.ne')
end Formalism.L2.Th1.F2
