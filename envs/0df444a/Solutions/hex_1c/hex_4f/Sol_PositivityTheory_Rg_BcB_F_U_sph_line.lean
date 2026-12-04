-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.sph_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:47:58.345487+00:00
-- url     : https://prove2.me/submissions/42b7aced-1a2e-40ef-8f0d-887984354bc9

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [instance] UFam.ft
namespace PositivityTheory.Rg.BcB.F.U
theorem _root_.solution (h1 : SphOne) (hE : GlobalTheory.BCT.Unr E) {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n}
    {K' : ∀ w : Pl E, Subgroup (UL n w)} (F : UFam S lam K') {B : Finset (Pl E)} (hB : LevelOff S B K') (i : F.ι)
    (w : Pl E) (hw : w ∈ S) (hwB : w ∉ B) : Module.finrank ℂ (fixed (F.σ i w).ρ (KL n w)) = 1 := by
  obtain ⟨-, h2, h3⟩ := (F.comp i).2.2.2 w hw
  have e := hB.2.2 w hwB
  have ho := (hB.2.1.1 w).1
  rw [e] at h2 ho
  exact h1 E hE n w _ h2 (h3 _ ho)
end PositivityTheory.Rg.BcB.F.U
