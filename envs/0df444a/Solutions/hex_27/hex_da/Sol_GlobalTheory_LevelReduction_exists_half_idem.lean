-- Prove2me | solution 1 for GlobalTheory.LevelReduction.exists_half_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:42:23.425185+00:00
-- url     : https://prove2.me/submissions/830d65fb-0321-4a59-98e8-19b146d030d9

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPart
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_LevelReduction_exists_gen_pow
import Theorems.hex_7b.hex_c5.Thm_GlobalTheory_LevelReduction_map_eq_one_of_sub
import Theorems.hex_20.hex_9b.Thm_GlobalTheory_LevelReduction_exists_div
import Theorems.hex_ca.hex_ea.Thm_GlobalTheory_LevelReduction_exists_idem_finset
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_GeoActCompare_resI_oToS
import Theorems.hex_e2.hex_0c.Thm_GlobalTheory_GeoLevel_not_isConjPl_of_le
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_IdemSupport_ev_add
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_IdemSupport_ev_zero
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_1e.hex_45.Thm_GlobalTheory_WeilIsogeny_exists_gen_pow
import Theorems.hex_55.hex_f8.Thm_P2M_GlobalTheory_IdemSupport_Comp_ext__fca03773c563
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_f4.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div
import Theorems.hex_8c.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_div
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelReduction
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open Formalism.L2.DIV (oToS idS frGL St pullFr)
open Formalism.IndefR.Lev (finE swapAE EAf)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.ParahoricLift GlobalTheory.GeoActCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
namespace GlobalTheory.LevelReduction
theorem _root_.solution (l : Level H) :
    ∃ (e : AE D) (p : Formalism.L2.Herm.intAf D.host.F D.host.E), e * e = e ∧ e * cA D e = 0 ∧ infPart D e = 0 ∧
      (p : EAf D) = finSw D e ∧ resI D.host.F l.Mb (half_ne_bot l) p = 1 ∧
      ∀ d : 𝓞 D.host.E, IsUnit (Ideal.Quotient.mk l.Mb d) → ∃ u, u * oToS D.host.F D.host.E d = p := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  have hT : ∀ Q, Q ∈ (Ideal.finite_factors (half_ne_bot l)).toFinset ↔ l.Mb ≤ Q.asIdeal := fun Q => by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le]
  generalize (Ideal.finite_factors (half_ne_bot l)).toFinset = T at hT
  obtain ⟨e, h0, h1, h2, h3⟩ := exists_idem_finset hΦ T fun P hP hP' =>
    GlobalTheory.GeoLevel.not_isConjPl_of_le l ((hT _).1 hP) ((hT _).1 hP') ((isConjPl_iff _ _).2 rfl)
  have he : e * e = e := hΦ.ext' (by rw [map_mul, h0, mul_zero]) fun Q => by
    rw [ev_mul]
    by_cases hQ : Q ∈ T
    · rw [h1 Q hQ, mul_one]
    · rw [h2 Q hQ, mul_zero]
  have he' : e * cA D e = 0 := hΦ.ext' (by rw [map_mul, h0, zero_mul, map_zero]) fun Q => by
    rw [ev_mul, ev_zero]
    by_cases hQ : Q ∈ T
    · rw [h3 Q hQ, mul_zero]
    · rw [h2 Q hQ, zero_mul]
  have hdiv : ∀ d : 𝓞 D.host.E, IsUnit (Ideal.Quotient.mk l.Mb d) → ∃ u : Formalism.L2.Herm.intAf D.host.F D.host.E,
      (u : EAf D) * (oToS D.host.F D.host.E d : Formalism.L2.Herm.intAf D.host.F D.host.E) = finSw D e := by
    intro d hd
    have hd' : ∀ Q ∈ T, d ∉ Q.asIdeal := fun Q hQ h => by
      have h4 := hd.map (Ideal.Quotient.factor ((hT Q).1 hQ))
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 h] at h4
      have := Q.isPrime
      exact not_isUnit_zero h4
    by_cases d0 : d = 0
    · have : e = 0 := hΦ.ext' (h0.trans (map_zero _).symm) fun Q => by
        rw [ev_zero, h2 Q fun hQ => hd' Q hQ (d0 ▸ zero_mem _)]
      exact ⟨0, by rw [this, map_zero, ZeroMemClass.coe_zero, zero_mul]⟩
    · exact exists_div hΦ he d0 fun Q hQ => hd' Q (by_contra fun h => hQ (h2 Q h))
  obtain ⟨u, hu⟩ := hdiv 1 (by rw [map_one]; exact isUnit_one)
  obtain ⟨p, hp⟩ : ∃ p : Formalism.L2.Herm.intAf D.host.F D.host.E, (p : EAf D) = finSw D e :=
    ⟨u * oToS D.host.F D.host.E 1, hu⟩
  refine ⟨e, p, he, he', h0, hp, ?_, fun d hd => ?_⟩
  · obtain ⟨x, hx, x0, hxQ⟩ := exists_gen_pow (half_ne_bot l)
    obtain ⟨w, hw⟩ := exists_div hΦ (e := 1 - e) (by linear_combination he) x0 fun Q hQ h => hQ (by
      have h5 := ev_add (Φ := Φ) (1 - e) e Q
      rw [sub_add_cancel, map_one, h1 Q ((hT Q).2 (hxQ Q h))] at h5
      exact left_eq_add.1 (h5.trans (add_comm _ _)))
    exact map_eq_one_of_sub _ (finSw D) _ hp hw
      ((resI_oToS l.Mb (half_ne_bot l) x).trans (Ideal.Quotient.eq_zero_iff_mem.2 hx))
  · obtain ⟨u, hu⟩ := hdiv d hd
    exact ⟨u, Subtype.ext (hu.trans hp.symm)⟩
end GlobalTheory.LevelReduction
