-- Prove2me | solution 1 for GlobalTheory.VecInv.Vac.place_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:23.388692+00:00
-- url     : https://prove2.me/submissions/0c20541a-010a-4e2b-b0f1-851a161e4d78

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_a5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosedSubgroupOfLocalStabilizerPairsStatement
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacterStatement
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Theorems.hex_09.hex_71.Thm_GlobalTheory_VecInv_Vac_cA_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d4.hex_51.Thm_GlobalTheory_PlaceModelSum_eq_zero_or_eq_of_placeIdem
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_PlaceModelSum_exists_add_conj
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_62.hex_9f.Thm_GlobalTheory_SplitCoord_alg_inj
import Theorems.hex_f5.hex_fe.Thm_GlobalTheory_StabDense_placeIdem_idem
import Theorems.hex_ff.hex_b4.Thm_GlobalTheory_VacInert_alg_inj
import Theorems.hex_44.hex_55.Thm_GlobalTheory_VacInert_cA_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VecInv GlobalTheory.VecInv.Vac
variable {D : D7}
namespace GlobalTheory.VecInv.Vac
theorem _root_.solution {P : Finset (Pl D.host.E)} {e : AE D} (he : IsIdemSum e P)
    {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (h : IsPlaceIdem D v ε) :
    (∃ e', IsSplitIdem D e' ∧ e' + cA D e' = algebraMap (AF D.host.F) (AE D) ε ∧
      e * algebraMap (AF D.host.F) (AE D) ε = e') ∨ algebraMap (AF D.host.F) (AE D) ε * e = 0 := by
  have hee : e * e = e := GlobalTheory.PlaceModelSum.IsOrthSum.idem (GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum he)
  have hec : e * cA D e = 0 := he.2
  have hεε : ε * ε = ε := GlobalTheory.StabDense.placeIdem_idem h
  set ι := algebraMap (AF D.host.F) (AE D) with hι
  have hιε : ι ε * ι ε = ι ε := by rw [← map_mul, hεε]

  set e' := e * ι ε with he'
  have h1 : e' * e' = e' := by
    rw [he']
    linear_combination (ι ε * ι ε) * hee + e * hιε
  have h2 : e' * cA D e' = 0 := by
    rw [he', map_mul, cA_alg]
    linear_combination (ι ε * ι ε) * hec
  have h3 : cA D e' * cA D e' = cA D e' := by rw [← map_mul, h1]

  obtain ⟨t, ht⟩ := GlobalTheory.PlaceModelSum.exists_add_conj e'
  have htt : t * t = t := by
    apply GlobalTheory.VacInert.alg_inj
    rw [map_mul, ht]
    linear_combination h1 + h3 + 2 * h2
  have h4 : ι ε * e' = e' := by
    rw [he']
    linear_combination e * hιε
  have h5 : ι ε * cA D e' = cA D e' := by
    have := congrArg (cA D) h4
    rwa [map_mul, cA_alg] at this
  have hεt : ε * t = t := by
    apply GlobalTheory.VacInert.alg_inj
    rw [map_mul, ht]
    linear_combination h4 + h5
  rcases GlobalTheory.PlaceModelSum.eq_zero_or_eq_of_placeIdem h htt hεt with h0 | h0
  · right
    have h6 : e' + cA D e' = 0 := by rw [← ht, h0, map_zero]
    rw [mul_comm]
    linear_combination e' * h6 - h1 - h2
  · left
    have h7 : e' + cA D e' = ι ε := by rw [← ht, h0]
    exact ⟨e', ⟨h1, h2, v, ε, h, h7⟩, h7, rfl⟩
end GlobalTheory.VecInv.Vac
