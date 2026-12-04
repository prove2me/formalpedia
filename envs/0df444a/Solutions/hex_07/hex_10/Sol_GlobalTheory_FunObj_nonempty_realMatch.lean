-- Prove2me | solution 1 for GlobalTheory.FunObj.nonempty_realMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:50:07.542376+00:00
-- url     : https://prove2.me/submissions/2bfb1a01-1cb1-475e-9bc5-338ff48f5454

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Theorems.hex_7e.hex_1b.Thm_GlobalTheory_FunObj_exists_isVac
import Theorems.hex_93.hex_22.Thm_GlobalTheory_FunObj_exists_rel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Mem_Th_OrthDec_exists_rel
import Theorems.hex_65.hex_d8.Thm_GlobalTheory_SecGlue_exists_rel
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_SecTwist_exists_rel
import Theorems.hex_53.hex_57.Thm_GlobalTheory_WeilTieCompare_exists_rel
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.FunObj
theorem _root_.solution (W : G.Weil) {μ₀ : T} (hL : L.Is μ₀) : Nonempty (RealMatch W) := by
  have h1 : ∀ i j, ∃ f : Sch G (.right i j), (i < D.R.m → j ≤ D.R.m → W.IsVac (.chi i j) f) ∧
      ∀ h : j = 0, f = (by subst h; exact W.vac i) := fun i j => by
    rcases j with _ | j
    · exact ⟨W.vac i, fun hi _ => W.vac_is i hi, fun _ => rfl⟩
    · by_cases h : i < D.R.m ∧ j + 1 ≤ D.R.m
      · obtain ⟨f, hf⟩ := exists_isVac W hL (p := .chi i (j + 1)) h
        exact ⟨f, fun _ _ => hf, fun h => by omega⟩
      · exact ⟨0, fun a b => absurd ⟨a, b⟩ h, fun h => by omega⟩
  have h2 : ∀ i j, ∃ f : Sch G (.down μ₀ i j), i ≤ D.R.m → j < D.R.m → W.IsVac (.mu μ₀ i j) f := fun i j => by
    by_cases h : i ≤ D.R.m ∧ j < D.R.m
    · obtain ⟨f, hf⟩ := exists_isVac W hL (p := .mu μ₀ i j) h
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose vX h1 using h1
  choose vT h2 using h2
  choose rel h3 using fun i j : ℕ => exists_rel (G := G) (.grid i (j + 1)) (.grid (i + 1) (j + 1)) (.grid i j) (.grid (i + 1) j)
  exact ⟨⟨vX, vT, fun i j => (h1 i j).1, fun _ => h2, fun i => (h1 i 0).2 rfl, rel, fun i j => (h3 i j).1,
    fun i j => (h3 i j).2.1, fun i j => (h3 i j).2.2⟩⟩
end GlobalTheory.FunObj
