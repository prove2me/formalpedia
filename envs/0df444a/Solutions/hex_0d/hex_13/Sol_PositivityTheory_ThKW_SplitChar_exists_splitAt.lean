-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.exists_splitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:59.725024+00:00
-- url     : https://prove2.me/submissions/b5f99512-874c-42ce-909a-2c48fa04652a

import Mathlib
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Theorems.hex_03.hex_6d.Thm_PositivityTheory_ThKW_SplitChar_singleV_mul
import Theorems.hex_bc.hex_1f.Thm_PositivityTheory_ThKW_SplitChar_exists_int
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_IdemModTwo_cA_tmul
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_ca.hex_ab.Thm_GlobalTheory_MovedSplit_exists_int
import Theorems.hex_3c.hex_a6.Thm_GlobalTheory_MovedSplit_exists_root
import Theorems.hex_b5.hex_51.Thm_GlobalTheory_MovedSplit_idem_tensor
import Theorems.hex_0d.hex_55.Thm_GlobalTheory_NormSum_RepAt_exists_int
import Theorems.hex_41.hex_d2.Thm_GlobalTheory_PrincInLevel_exists_int
import Theorems.hex_f3.hex_ff.Thm_GlobalTheory_SplitDetCharF_sig_invol
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_94.hex_70.Thm_GlobalTheory_SplitIdem_idem_tensor
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_SplitPlace_exists_root
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitCharTrivial GlobalTheory.SplitIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution {c : E ≃ₐ[F] E} (h : IsCMExt F E (c : E →ₐ[F] E)) (v : HeightOneSpectrum (𝓞 F))
    (hv : SplitPl c v) : ∃ e : AEF F E, IsSplitIdemF (c : E →ₐ[F] E) e ∧ e + cAF (c : E →ₐ[F] E) e = pl E v := by
  obtain ⟨P, hP, hPv, a, ha, b, hb, hbP⟩ := hv
  have hcc : ∀ x, c (c x) = x := GlobalTheory.SplitDetCharF.sig_invol h
  obtain ⟨t, ht, ht'⟩ := exists_int h (a + b) (by
    show c ((a : E) + b) = (a : E) + b
    rw [hb, map_add, hcc, add_comm])
  obtain ⟨n, hn, hn'⟩ := exists_int h (a * b) (by
    show c ((a : E) * b) = (a : E) * b
    rw [hb, map_mul, hcc, mul_comm])
  have htv : t ∉ v.asIdeal := by
    rw [← hPv, Ideal.mem_comap, ht]
    exact fun h => hbP ((Ideal.add_mem_iff_right P ha).1 h)
  have hnv : n ∈ v.asIdeal := by
    rw [← hPv, Ideal.mem_comap, hn]
    exact Ideal.mul_mem_right _ _ ha
  obtain ⟨r, u, hr, hu⟩ := GlobalTheory.MovedSplit.exists_root F v t n htv hnv
  have key := GlobalTheory.MovedSplit.idem_tensor (placeHom F v) (fun s y => by
      refine Prod.ext (mul_zero _).symm ?_
      show singleV F v _ = algebraMap F (Af F) s * singleV F v y
      rw [singleV_mul, AlgHom.commutes])
    (cAF (c : E →ₐ[F] E)) (a : E) (b : E) (t : F) (n : F) (r : Fv F v) (u : Fv F v)
    (fun x => by rw [cA_tmul, map_one]) (fun x => by rw [cA_tmul, hb]; rfl) ht' hn'
    (congrArg Subtype.val hr) (congrArg Subtype.val hu) _ rfl
  exact ⟨_, ⟨key.1, key.2.1, v, _, ⟨_, rfl, evalV_singleV_same _ v 1, fun w hw => evalV_singleV_ne _ v _ hw⟩, key.2.2⟩,
    key.2.2⟩
end PositivityTheory.ThKW.SplitChar
