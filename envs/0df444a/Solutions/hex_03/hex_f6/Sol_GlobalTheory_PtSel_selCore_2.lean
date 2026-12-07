-- Prove2me | solution 2 for GlobalTheory.PtSel.selCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:09.656514+00:00
-- url     : https://prove2.me/submissions/58ff75c6-7dfa-4ce5-8e92-ceed001cb524

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRhoConjLatTpsi
import Definitions.hex_67.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SPiTopEqSTLoc
import Definitions.hex_11.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalHomOfNatCast
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
import Definitions.hex_07.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameCharEqOne
import Theorems.hex_7b.hex_46.Thm_GlobalTheory_PtSel_sel_at
import Theorems.hex_65.hex_31.Thm_GlobalTheory_PtCore_SameTwist_exists_heq
import Theorems.hex_fd.hex_dd.Thm_GlobalTheory_PtCore_SameTwist_twOf_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.PtSel
namespace GlobalTheory.PtSel
theorem _root_.solution : GlobalTheory.TwSys.Cheb → ∀ (D : D7) (C : NChoice D), NChTie D C → TriplesGood D → GoodPtRow D →
    ResAbsIrr D → SameTwist D C →
    ∀ ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i)),
      (∀ i, ∀ π ∈ D.nd.Zgood i, GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.IsRhoPt D i π (ρ i π)) → SelCore D C ρ := by
  intro hC D C hTie hT hG hR hS ρ hρ i π hπ
  obtain ⟨f, hf, hs⟩ := hS.exists_heq i
  obtain ⟨s, h1, h2, h3⟩ := sel_at hC D hT hG hR i (ρ i) π hπ (hρ i π hπ) _ (hTie.twOf_eq i) _ _ f hf hs
  rw [hTie.Q_eq i] at h3
  exact ⟨s, h1, h2.trans (hTie.twSide_eq i), h3⟩
end GlobalTheory.PtSel
