-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.one_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:28.128807+00:00
-- url     : https://prove2.me/submissions/f2d89e35-e4ca-4cef-ac8d-507c6b168c7e

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_02.hex_1e.Thm_GlobalTheory_CompanionTheory_FmPowP_actS_sum
import Theorems.hex_31.hex_a1.Thm_GlobalTheory_CompanionTheory_FmPowP_exists_fam
import Theorems.hex_8d.hex_e1.Thm_GlobalTheory_CompanionTheory_FmPowP_fm_self
import Theorems.hex_a6.hex_c5.Thm_GlobalTheory_CompanionTheory_FmPowP_one_ofLev
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] {S : Set (Pl E)} {P : Finset (Pl E)} {B : Block E}
  {e : B.κ ≃ ∀ w : P, κ w} {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw B.a w × GLw B.b w)} {L : LM κ B.a B.b}
variable (hAlg : FmAlg) (hAt : FmAtP) (hCM : Tail.ConvMul) (hAct : ActAlg) (hId : ActIdem) (hS : IsSection S)
  (hP : (↑P : Set (Pl E)) ⊆ S) (hU₁ : IsLev U₁) (hU₂ : IsLev U₂) (hok : L.Ok P) (hs : ∀ w, L.s w = idem (U₁ w))
  (ht : ∀ w, L.t w = idem (U₂ w))
  (hinv : ∀ w ∈ P, ∀ x y, ∀ u ∈ U₁ w, ∀ g, L.m w x y (u * g) = L.m w x y g ∧ L.m w x y (g * u) = L.m w x y g)
include hAct hAt hId hS hP hU₁ hU₂ hok hs ht hinv
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution (u v : P) (huv : u ≠ v) (G : Unit × B.κ → H E B.a B.b → ℂ) (hG : ∀ i, OfLev S U₁ U₂ (G i)) :
    convF B.ν (fm S P B e (sel U₁ L {u.1})) (convF B.ν (fm S P B e (sel U₁ L {v.1})) G) =
      convF B.ν (fm S P B e (sel U₁ L {v.1})) (convF B.ν (fm S P B e (sel U₁ L {u.1})) G) := by
  have hO := fun (t : P) => one_ofLev (e := e) hAt hAct hId hS hP hU₁ hU₂ hok hs ht hinv t G hG
  have hF := fun (t : P) (H' : Unit × B.κ → H E B.a B.b → ℂ) (hH : ∀ i, OfLev S U₁ U₂ (H' i)) (p : Unit) (X) =>
    fm_self (e := e) hAt hId hS hP hU₁ hU₂ hok hs ht t H' hH p X
  funext ⟨p, x⟩
  have expand : ∀ (s t : P), s ≠ t → convF B.ν (fm S P B e (sel U₁ L {s.1})) (convF B.ν (fm S P B e (sel U₁ L {t.1})) G) (p, x) =
      ∑ y : κ s.1, ∑ z : κ t.1, actP s.1 (L.m s.1 (e x s) y) (actP t.1 (L.m t.1 (e x t) z)
        (G (p, e.symm (Function.update (Function.update (e x) s y) t z)))) := by
    intro s t hst
    have h1 := hF s _ (hO t) p (e x)
    rw [Equiv.symm_apply_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hF t G hG p, Function.update_of_ne (Ne.symm hst)]
    obtain ⟨φ, hφ, hφv⟩ := exists_fam hU₁ hok (e x) s (e x s) y
    obtain ⟨ψ, hψ, hψv⟩ := exists_fam hU₁ hok (e x) t (e x t) (e x t)
    rw [← hφv]
    refine actS_sum hAct hS hφ hok.2 (Sum.inl ⟨s.1, hP s.2⟩) _ fun z _ => ?_
    obtain ⟨χ, hχ, hχv⟩ := exists_fam hU₁ hok (e x) t (e x t) z
    rw [← hχv]
    have hz := (hG (p, e.symm (Function.update (Function.update (e x) s y) t z))).1
    exact (hAct E B.a B.b S hS χ L.t χ L.t hχ hok.2 hχ hok.2 _ _ hz hz
      (Sum.inl ⟨t.1, hP t.2⟩) (Sum.inl ⟨t.1, hP t.2⟩)).1
  rw [expand u v huv, expand v u (Ne.symm huv), Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨φ, hφ, hφv⟩ := exists_fam hU₁ hok (e x) u (e x u) y
  obtain ⟨ψ, hψ, hψv⟩ := exists_fam hU₁ hok (e x) v (e x v) z
  rw [Function.update_comm huv, ← hφv, ← hψv]
  have hne : (Sum.inl ⟨u.1, hP u.2⟩ : Slot S) ≠ Sum.inl ⟨v.1, hP v.2⟩ := by
    intro h
    have h2 := Sum.inl_injective h
    exact huv (Subtype.ext (Subtype.mk.inj h2))
  have hz := (hG (p, e.symm (Function.update (Function.update (e x) v z) u y))).1
  exact (hAct E B.a B.b S hS φ L.t ψ L.t hφ hok.2 hψ hok.2 _ _ hz hz _ _).2.2.1 hne
end GlobalTheory.CompanionTheory.FmPowP
