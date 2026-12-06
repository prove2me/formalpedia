-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.choiceS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:33:39.055485+00:00
-- url     : https://prove2.me/submissions/b8bb8e94-94e1-47ee-9e48-a487180b68fd

import Definitions.hex_53.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_Choice
import Definitions.hex_9b.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_FixedEquiv
import Theorems.hex_b5.hex_c4.Thm_PositivityTheory_Rg_BcB_F_Choice_hk_equiv
import Theorems.hex_14.hex_49.Thm_PositivityTheory_Rg_BcB_F_Choice_fixed_equiv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice
namespace PositivityTheory.Rg.BcB.F.Choice
theorem _root_.solution
    (hI : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
      PositivityTheory.Rg.BcN.F2.IsolateAt (w.adicCompletion E) (Fin n))
    (hF : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
      PositivityTheory.Rg.BcN.F2.FinSubq (w.adicCompletion E) (Fin n))
    (hP : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
      PositivityTheory.Rg.BcN.F2.ProdFinLen (w.adicCompletion E) (Fin n)) : ChoiceS := by
  intro E _ _ _ n w K' hKo hKc P hP0 k D
  have hs : ∀ j, IsSmooth (prodAt (D j) w) := fun j => GlobalTheory.SmGL.isSmooth_parInd _ _
  have hfl : ∀ j, GlobalTheory.SmGL.HasFiniteLength (prodAt (D j) w) := fun j =>
    hP E n w (Fin (D j).c) (fun i => Fin ((D j).N i)) (GlobalTheory.SmGL.stdBlocks (D j).N (D j).h)
      (fun i => ((D j).σ i w).V) (fun i => ((D j).σ i w).ρ) (fun i => ((D j).σ i w).smooth)
      (fun i => ((D j).σ i w).irred)
  choose J hJ W hW1 hW2 τ hτ hcov using fun j => hF E n w _ (prodAt (D j) w) (hs j) (hfl j)
  let _ : ∀ j, Fintype (J j) := hJ
  let _ : ∀ j i, AddCommGroup (W j i) := hW1
  let _ : ∀ j i, Module ℂ (W j i) := hW2
  let I : Type := Σ j : Fin k, {i : J j // IsEmpty ((τ j i).Equiv P.ρ)}
  obtain ⟨e, hIk, v₀, hv₀, l, hl1, hl, hkill⟩ :=
    hI E n w K' hKo hKc P.V P.ρ P.smooth P.irred hP0 I (fun x => W x.1 x.2.1) (fun x => τ x.1 x.2.1)
      (fun x => (hτ x.1 x.2.1).1) (fun x => (hτ x.1 x.2.1).2.1) (fun x => x.2.2)
  refine ⟨e, hIk, ⟨v₀, hv₀, l, hl1, hl⟩, ?_⟩
  intro j τ' hsub hne v hv
  obtain ⟨i, ⟨φ⟩⟩ := hcov j τ'.V τ'.ρ τ'.irred hsub
  have hi : IsEmpty ((τ j i).Equiv P.ρ) := ⟨fun ψ => hne.false (φ.trans ψ)⟩
  apply φ.toLinearEquiv.injective
  rw [hk_equiv, map_zero]
  exact hkill ⟨j, i, hi⟩ _ (fixed_equiv φ K' v hv)
end PositivityTheory.Rg.BcB.F.Choice
