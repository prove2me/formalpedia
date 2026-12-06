-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.SetupAlgPf.comm_lem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:45.99547+00:00
-- url     : https://prove2.me/submissions/c9986961-9ade-43cf-858c-c232322fbf39

import Definitions.hex_c9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupExOf
import Definitions.hex_52.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupAlgPf
import Theorems.hex_e7.hex_6b.Thm_PositivityTheory_Rg_BcB_F_SetupAlgPf_commute_of_adjoin
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.SetupAlgPf
variable {ι : Type} {H : ι → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
  [∀ s, CompleteSpace (H s)] {d : ℕ} {Γ : Type}
namespace PositivityTheory.Rg.BcB.F.SetupAlgPf
theorem _root_.solution (gen : Γ → Prod' H d) (β : ∀ s, H s →L[ℂ] H s)
    (hb : ∀ s x, Commute (β s) ((gen x).1 s) ∧ Commute (β s) (star ((gen x).1 s))) (s : ι) (g : Alg gen) :
    Commute (β s) (Rb gen s g) :=
  commute_of_adjoin (evB s) (β s) _ (by rintro _ ⟨x, rfl⟩; exact hb s x) _ g.2
end PositivityTheory.Rg.BcB.F.SetupAlgPf
