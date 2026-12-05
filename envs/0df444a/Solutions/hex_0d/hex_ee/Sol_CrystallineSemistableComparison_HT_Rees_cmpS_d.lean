-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Rees.cmpS_d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:47:39.133829+00:00
-- url     : https://prove2.me/submissions/dae659e9-b9ed-4579-b3a7-a964976515dc

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmpPutSucc
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Theorems.hex_c7.hex_c7.Thm_CrystallineSemistableComparison_HT_Rees_inc_cmpS
import Theorems.hex_04.hex_9a.Thm_CrystallineSemistableComparison_HT_Rees_inc_inj
import Theorems.hex_12.hex_ca.Thm_GlobalTheory_CompanionTheory_ReesDown_cmp_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Polynomial
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Rees
open CH B GlobalTheory.CompanionTheory.ReesDown
variable {R : Type} [CommRing R] {D : Type u} [Category.{v} D] {F : D ⥤ ModuleCat.{w} R} (Ψ : Flt F)
theorem solution (r j : ℕ) (f : Cn Ψ.rees j) : cmpS Ψ r (j + 1) (d Ψ.rees j f) = d _ j (cmpS Ψ r j f) := by
  exact inc_inj Ψ r _ (by rw [inc_cmpS, cmp_d, ← Mor.d_pullC, inc_cmpS])
