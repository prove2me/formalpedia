-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.exists_inertia_charpoly_factor_of_tame_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:16:55.956281+00:00
-- url     : https://prove2.me/submissions/c204c8ae-171e-47c0-99ce-0bff805d73c6

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_SumRepresentations_charpoly_clause_of_chebotarev
import Theorems.hex_98.hex_5f.Thm_Formalism_MainNotions_SumRepresentations_contQ_of_continuous
import Theorems.hex_e1.hex_66.Thm_Formalism_MainNotions_SumRepresentations_weil_deligne_clause_of_decomposition
import Theorems.hex_a1.hex_42.Thm_Formalism_MainNotions_SumRepresentations_mult_of_rhobar
import Theorems.hex_52.hex_8e.Thm_Formalism_MainNotions_SumRepresentations_rootMult_le_of_maps
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (A : NAut N) (hC : Cheb N) (hr : GoodR N i r) (hT : At.TieGal N A) (hTY : At.MonodromyInertiaType N A)
    (w : PlE H) (hS : w ∈ N.S i) (hg : ∃ k, w ∈ placesOver H.E (H.g k))
    (hL : At.LGCat N r A w)
    (rb : G H.E N.Om →* GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) (hrb : IsRhoBar N i rb)
    (hnr : ¬ (((rb (N.gam0 i w) : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly).IsRoot
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)))) :
    ∃ Pp : Polynomial (N.T i),
      IsUnit (Pp.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
      ∀ x, ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
        Polynomial.aeval ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i))
            (Pp.map ((Pi.evalRingHom (fun _ : N.X i => N.O i) x).comp (N.T i).val.toRingHom)) *
          (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0 := by
  have hw : w ∉ placesOver H.E (N.l i) := N.SQ_l i w (Or.inl hS)
  have hcont : ∀ x, At.ContQ N i (mapRep (iotaOQ N A i) (r x)) :=
    fun x => contQ_of_continuous N A i (r x) (hr x).1
  have hmult := mult_of_rhobar N r hC hr rb hrb w hw hnr
  refine weil_deligne_clause_of_decomposition N r A hT (charpoly_clause_of_chebotarev N hC i r hr) w hw hcont (fun x => ?_) hmult
  obtain ⟨P, -, hP⟩ := hL x
  have hinj : Function.Injective (iotaO N A i) :=
    ((A.iotaQC i).injective.comp (A.iotaQ i).injective).comp
      (IsFractionRing.injective (N.O i) (FractionRing (N.O i)))
  have hine : A.inePol (A.locV i P w) (N.gam0 i w) =
      (((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).charpoly).map (iotaO N A i) := by
    rw [← A.inePol_tw (A.locV i P w) ((1 - (R.nV : ℝ)) / 2) _ (N.locNd_chebotarevPlace_mem i w), ← hP,
      ← A.wdOf_ine i _ w hw (hcont x) _ (N.locNd_chebotarevPlace_mem i w)]
    have : ((mapRep (iotaOQ N A i) (r x) (N.gam0 i w) : GL _ _) :
        Matrix (Fin R.nV) (Fin R.nV) (Qbar (N.l i))) =
        ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).map (iotaOQ N A i) := rfl
    rw [this, Matrix.charpoly_map, Polynomial.map_map]
    rfl
  have hle : (A.inePol (A.locV i P w) (N.gam0 i w)).rootMultiplicity
      (iotaO N A i (chi1 N i (N.gam0 i w))) ≤ R.t := by
    rw [hine]
    refine (rootMult_le_of_maps (iotaO N A i) hinj (IsLocalRing.residue (N.O i)) _
      (Matrix.charpoly_monic _) _).trans (le_of_eq ?_)
    rw [← Matrix.charpoly_map]
    exact hmult x
  obtain ⟨a, b, h1, -, h3, h4, h5⟩ := hTY.2.1 i P w hS hg (N.restN_tameGenerator_generates i w (Or.inl hS)).2 hle
  refine ⟨A.lpTw a ((1 - (R.nV : ℝ)) / 2), A.lpTw b ((1 - (R.nV : ℝ)) / 2), ?_, ?_, ?_, ?_⟩
  · rw [hP, h1, A.lpTw_sum]
  · rw [A.lpDim_tw, h3]
  · exact (A.monomial_twist_iff _ _).2 h4
  · intro σ hσ
    rw [A.inePol_tw _ _ σ hσ, h5 σ hσ]
end Formalism.MainNotions.SumRepresentations
