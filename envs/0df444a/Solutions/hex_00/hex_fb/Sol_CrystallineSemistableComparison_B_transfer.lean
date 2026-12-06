-- Prove2me | solution 1 for CrystallineSemistableComparison.B.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:49.45774+00:00
-- url     : https://prove2.me/submissions/36aa77a6-8a6f-4833-bc52-b52418512d34

import Mathlib
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_bb.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsE
import Definitions.hex_e3.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlue
import Definitions.hex_ce.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlob
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_da.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FLineUniv
import Definitions.hex_0f.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesUp
import Definitions.hex_08.hex_c8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesDown
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Theorems.hex_7e.hex_b2.Thm_CrystallineSemistableComparison_B_pull_factor
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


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
open CategoryTheory DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg CH
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {F : C ⥤ ModuleCat.{0} R}
    {F' : C' ⥤ ModuleCat.{0} R} (m : Mor F F' (RingHom.id R)) (h : ∀ T, Function.Bijective (m.τ T)) (j : ℕ) (s : R)
    (S : Submodule R (H F j)) (H₁ : InjUpTo s ((Mor.restrict F m.G).pull j))
    (H₂ : ∀ y, ∃ x ∈ S, (Mor.restrict F m.G).pull j x = s • y) :
    UpTo s (m.pull j) ∧ ∀ y, ∃ x ∈ S, m.pull j x = s • y := by
  obtain ⟨e, he, hm⟩ := pull_factor m h j
  have h2 : ∀ y, ∃ x ∈ S, m.pull j x = s • y := fun y => by
    obtain ⟨y', rfl⟩ := he.2 y
    obtain ⟨x, hx, e'⟩ := H₂ y'
    exact ⟨x, hx, by rw [hm, e', map_smul]⟩
  refine ⟨⟨fun x hx => H₁ x (he.1 ?_), fun y => (h2 y).imp fun _ hx => hx.2⟩, h2⟩
  rw [← hm, hx, map_zero]
end CrystallineSemistableComparison.B
