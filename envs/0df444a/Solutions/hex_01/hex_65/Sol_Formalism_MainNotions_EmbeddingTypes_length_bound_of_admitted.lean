-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.length_bound_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:17.819787+00:00
-- url     : https://prove2.me/submissions/1f1740ff-bb6c-4f6d-9603-35696f3762d4

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_85.hex_22.Thm_Formalism_MainNotions_EmbeddingTypes_rank_le_row
import Theorems.hex_04.hex_9a.Thm_Formalism_MainNotions_EmbeddingTypes_rowAt_of_lift
import Theorems.hex_1f.hex_f0.Thm_Formalism_MainNotions_EmbeddingTypes_cloud_sign
import Theorems.hex_eb.hex_67.Thm_Formalism_MainNotions_EmbeddingTypes_locDeg_conj
import Theorems.hex_a7.hex_76.Thm_Formalism_MainNotions_EmbeddingTypes_lenOl_OL_ne_top
import Theorems.hex_02.hex_19.Thm_Formalism_MainNotions_EmbeddingTypes_exists_std
import Theorems.hex_e2.hex_21.Thm_Formalism_MainNotions_EmbeddingTypes_multW_eq
import Theorems.hex_5c.hex_17.Thm_Formalism_MainNotions_LargeLevelLemmas_splits_coef
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : Decl D i)
variable {ep : Bool}
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' : ℕ) (c0 : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hL : hypL i)
    (hD : hypDecl i dc ep) (hπ : π ∈ D.nd.Z i) (hG2 : admG2 i r ep) (hBl : ambBlock i r ρ π)
    (hBK : admBK i) (hTie : TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i) (hLift : LiftExponentDualPlaces i r dc e') (hH0 : H0ColumnLengthBound i ρ π dc c0)
    (hDual : ambDual i ρ π dc) (hT2 : ambT2 i ρ π dc) (hFil : ambFil i r ρ π dc)
    (hH1f : H1fFiniteRankTorsion i ρ π dc) (hCont : ambCont i r ρ π) (hTD : ambTypeD i ep) :
    ColengthRowPlaceBound i r ρ π dc e' c0 := by
  intro u hu w hw huw C hC
  have hwr : w ∈ dc.row := (hD.2 w).2 ⟨u, hu, huw⟩
  have hu' := (dc.cover u).1 (Or.inr hu)
  have hg0 := hL.2.2.2.1
  have hg1 := hL.2.2.2.2
  have hU : PlTypeUe i u hu' ep := (hD.1 u hu').1 hu
  have hrk := rank_le_row (Br.PD D.loc D.nbr i w hw) (matRep (locC C (T2O D.nd i ρ π)))
    (hBK.1 w hw C).2.1 (LargeLevelLemmas.splits_coef C) ((hCont w hw C).2 hπ).2 (hT2 hπ w hw hwr C).1
    (hT2 hπ w hw hwr C).2.2 ((hFil.2 hπ).2 w hw hwr C) D.R.m
    (fun τ => by
      obtain ⟨Cl, Lo, hsh⟩ := (hG2 hg0 hg1 w hw C).2.2 τ
      have hs := hsh π
      have hE : ¬ EmbU C ep τ := fun ⟨τ₀, h1, _⟩ => hTD u hu' hU w hw huw τ₀ h1
      rw [if_neg hE] at hs
      obtain ⟨s, S, η, hs0, -, -, hcl, -⟩ := hs.1
      refine ⟨Cl, Lo, fun a ha => ?_, le_of_eq hs.2.2.1, fun a => ?_⟩
      · have := cloud_sign (-1) Cl s hs0 (fun a ha => (hcl a ha).1) a ha
        omega
      · rw [hDual hπ w hw hwr C τ a]
        exact multW_eq i r ρ π hπ hg0 hg1 hBl w hw C τ (-1) Cl Lo hs (-a - 1))
  have hdeg : finrank ℚ_[D.nd.l i] (Br.Kw D.nbr i w hw) = locDeg D.host.E w := (hTie w hw).2.2
  rw [hdeg, locDeg_conj w huw] at hrk
  obtain ⟨L2, hL2⟩ := exists_std C (T2O D.nd i ρ π)
  exact rowAt_of_lift (Br.PD D.loc D.nbr i w hw) _ (locC C (T2O D.nd i ρ π)) L2 hL2 e'
    (hLift w hw hwr C hC) _ (locDeg D.host.E u) D.R.m D.R.r (c0 u) (lenInvD L2)
    (hH1f hπ w hw hwr C L2 hL2 e') hrk (hH0 hπ u hu w hw huw C hC L2 hL2)
    (lenOl_OL_ne_top _ (Br.PD_p D.loc D.nbr i w hw) C.LL)
end Formalism.MainNotions.EmbeddingTypes
