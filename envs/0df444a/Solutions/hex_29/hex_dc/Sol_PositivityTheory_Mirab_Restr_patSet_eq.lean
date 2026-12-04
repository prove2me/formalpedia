-- Prove2me | solution 1 for PositivityTheory.Mirab.Restr.patSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:58.954927+00:00
-- url     : https://prove2.me/submissions/3cf76e23-4815-4d25-9624-c696da583be1

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_80.hex_3b.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndFacts
import Definitions.hex_69.hex_37.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_CuspidalRestrictsToInduced
import Theorems.hex_fa.hex_ff.Thm_PositivityTheory_Mirab_Restr_mem_upU
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Restr
open ReciprocityTheory.Ty.Fin
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
namespace PositivityTheory.Mirab.Restr
theorem _root_.solution : patSet k (fun i j : Fin d => i < j) = (upU d k : Set (GL (Fin d) k)) := by
  ext u
  rw [SetLike.mem_coe, mem_upU]
  constructor
  · intro h
    refine ⟨fun i j hij => (h i j).2 (ne_of_gt hij) (not_lt.2 hij.le), fun i => (h i i).1 rfl⟩
  · rintro ⟨h1, h2⟩ i j
    refine ⟨fun e => e ▸ h2 i, fun hne hlt => h1 i j (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))⟩
end PositivityTheory.Mirab.Restr
