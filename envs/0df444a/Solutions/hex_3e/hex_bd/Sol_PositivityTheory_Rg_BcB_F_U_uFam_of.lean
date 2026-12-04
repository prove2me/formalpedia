-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.uFam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:07:05.89551+00:00
-- url     : https://prove2.me/submissions/d59f8b15-20e6-456e-b543-83589b619bb3

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
theorem _root_.solution (h : USide) (hE : GlobalTheory.BCT.Unr E) (hn : 1 ≤ n) {S : Set (Pl E)} (hS : IsSection S)
    (lam : InfinitePlace E → DomWeight n) {K' : ∀ w : Pl E, Subgroup (UL n w)}
    (hK : IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K') : Nonempty (UFam S lam K') := by
  obtain ⟨ι, _, π, σ, h1, h2, h3⟩ := h E hE n hn S hS lam K' hK
  exact ⟨⟨ι, π, σ, h1, h2, h3⟩⟩
end PositivityTheory.Rg.BcB.F.U
