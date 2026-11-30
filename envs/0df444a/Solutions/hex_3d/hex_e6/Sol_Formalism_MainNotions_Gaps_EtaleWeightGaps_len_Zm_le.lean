-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.len_Zm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:20.397795+00:00
-- url     : https://prove2.me/submissions/2785b52d-71a9-4696-89aa-e38e9b76c95a

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_e7.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_C_mem
import Theorems.hex_a7.hex_1e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_monomial_mem
import Theorems.hex_f3.hex_53.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_addVal_le_vAdd
import Theorems.hex_bb.hex_bc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_uV_smul
import Theorems.hex_ee.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_ext
import Theorems.hex_40.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_integralForms_eq_span_image
import Theorems.hex_84.hex_ab.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_zSum
import Theorems.hex_58.hex_a3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_iterated_weight_at_vanishingOrder
import Theorems.hex_fa.hex_f9.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_exists_zFam
import Theorems.hex_ab.hex_7b.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_len_le_gaussC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (G : GlobalFamilyData X (addL wF wL T) wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
    (hfg : (B.Mlat j (addL wF wL T)).FG) (hDT : WeightFamilies.dimY D j ≤ T)
    (hw : ∀ k, G.w k ∈ B.Mlat j wL) (hth0 : ∀ k, G.th0 k ∈ B.Mlat j (X.wF0 wL wF))
    (hal : ∀ k, ∑ i, G.alz k i = a0 D j T)
    (hzc : ∀ k β, X.inc _ (G.zc k β) = (Formalism.MainNotions.Gaps.SizeBoundsAlt.zPoly X G.w (G.alz k) (G.th0 k)).coeff β)
    (hdet : ∃ φ : Fin G.rz → B.Cusp j (addL wF wL T) →ₗ[B.KO] B.KO, Formalism.MainNotions.Gaps.SizeBoundsAlt.detPoly φ G.zc ≠ 0) :
    Module.length (Op X la G.N) (↥(Zm G la) ⧸ (Zl G la).comap (Zm G la).subtype) ≤
      (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j (addL wF wL T)) G.zc la : ℕ∞) := by
  obtain ⟨z', hz1, hz2⟩ := SizeBoundsAlt.exists_zFam X (addL wF wL T) wL (X.wF0 wL wF) (a0 D j T) (iterated_weight_at_vanishingOrder X wL wF T hDT)
    G.w hw G.th0 hth0 G.alz hal
  have hz : ∀ k β, G.zc k β ∈ B.Mlat j (addL wF wL T) := fun k β => by
    have : G.zc k β = z' k β := X.inc_inj _ ((hzc k β).trans (hz1 k β).symm)
    rw [this]; exact hz2 k β
  have hZg : Zg G la = Set.range fun k => ∑ β ∈ (G.zc k).support,
      jF X la G.N (MvPolynomial.monomial β 1) • uV X la G.N (addL wF wL T) (G.zc k β) := by
    ext f
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext ((coe_zSum X la G.w _ (G.alz k) (G.th0 k) (G.zc k) (hzc k)).trans hk.symm)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, coe_zSum X la G.w _ (G.alz k) (G.th0 k) (G.zc k) (hzc k)⟩
  have key := SizeBoundsAlt.len_le_gaussC hfg hz hdet la (R := Op X la G.N) (F := Kp X la G.N) (jF X la G.N)
    (jF_C_mem X la G.N) (jF_monomial_mem X la G.N) (addVal_le_vAdd X la G.N) (uV X la G.N (addL wF wL T))
    (uV_smul X la G.N _) (exists_ext X la G.N _) (Zl G la) (by unfold Zl; rw [hZg])
  unfold Zm ZK
  rw [integralForms_eq_span_image, hZg]
  exact key
end Formalism.MainNotions.Gaps.EtaleWeightGaps
