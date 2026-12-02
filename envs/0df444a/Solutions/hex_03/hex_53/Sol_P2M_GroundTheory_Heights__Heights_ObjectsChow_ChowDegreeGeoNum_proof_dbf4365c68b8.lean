-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_ChowDegreeGeoNum_proof_dbf4365c68b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:11.34249+00:00
-- url     : https://prove2.me/submissions/333194f2-346a-4dbd-beaa-1a573de74b41

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum
import Theorems.hex_f1.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060
import Theorems.hex_72.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_linForm_single_82cba8bd1c69
import Theorems.hex_69.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
namespace ChowDegreeGeoNum
theorem _root_.solution (hS : ChowDegreeSection.Statement) (hP : ChowDegreeClosedPoint.Statement)
    (hR : ReductionModP.Statement) (hC : SectionCycleModP.Statement) (hL : PointLengthModP.Statement) :
    ChowDegreeGeoNum.Statement := by
  intro n e p W F _ hp hW hpW hdim hsurj h0
  have := perfectField_of_intCast_surjective F p hp hsurj h0
  induction e generalizing W with
  | zero =>
    obtain ⟨hI, hIdim, hX⟩ := hR n p W F hp hW hpW hsurj h0
    have hrel := hW.2.2
    have hiW : (X ⟨(), (hrel ()).choose⟩ : MRing (PBlk n)) ∉ W := (hrel ()).choose_spec
    have hpt := hP F n _ (hrel ()).choose hI (hIdim.trans hdim) (by rwa [hX])
    rw [geoNum, dif_pos hrel]
    have hrange : Set.range (fun k : Unit => (X ⟨k, (hrel k).choose⟩ : MRing (PBlk n)) - 1) =
        {(X ⟨(), (hrel ()).choose⟩ : MRing (PBlk n)) - 1} := by
      rw [Set.range_unique]
    rw [hrange, hL n p W F hp hW hpW hsurj h0 (hrel ()).choose]
    exact_mod_cast hpt
  | succ e ih =>
    obtain ⟨hI, hIdim, hX⟩ := hR n p W F hp hW hpW hsurj h0
    have hrel := hW.2.2
    have hiW : (X ⟨(), (hrel ()).choose⟩ : MRing (PBlk n)) ∉ W := (hrel ()).choose_spec
    have hXi : linForm (Pi.single (hrel ()).choose (1 : F)) ∉
        (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F)) := by
      rw [linForm_single, hX]
      exact hiW
    have hsec := hS F n e _ _ hI (hIdim.trans hdim) hXi
    rw [hC n p W F hp hW hpW hsurj h0 _ hiW,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at hsec
    show (chowDegree _ (e + 2) : ℤ) = _
    rw [hsec, geoNum, dif_pos hrel]
    simp only [Fintype.sum_unique, one_mul, Finsupp.sum, Nat.cast_sum, Nat.cast_mul]
    have hfin := ReciprocityTheory.ChartRestriction.G.Geo.divSupp_finite W (X ⟨(), (hrel ()).choose⟩ : MRing (PBlk n))
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    classical
    have hval : ∀ W', ReciprocityTheory.ChartRestriction.G.Geo.divCycle W (X ⟨(), (hrel ()).choose⟩) W' =
        if W' ∈ divSupp W (X ⟨(), (hrel ()).choose⟩) then
          multAt (W ⊔ Ideal.span {(X ⟨(), (hrel ()).choose⟩ : MRing (PBlk n))}) W' else 0 := by
      intro W'
      simp [ReciprocityTheory.ChartRestriction.G.Geo.divCycle, Finsupp.ofSupportFinite_coe]
    refine Finset.sum_subset (fun W' hW' => ?_) (fun W' _ hW' => ?_) |>.trans (Finset.sum_congr rfl ?_)
    · rw [Set.Finite.mem_toFinset]
      by_contra h
      exact Finsupp.mem_support_iff.mp hW' (by rw [hval, if_neg h])
    · rw [Finsupp.notMem_support_iff.mp hW', Nat.cast_zero, zero_mul]
    · intro W' hW'
      rw [Set.Finite.mem_toFinset] at hW'
      obtain ⟨hW'p, hle, hW'dim⟩ := divSupp_X hW hdim hiW hW'
      rw [hval, if_pos hW', ih W' hW'p (hle hpW) hW'dim]
      rfl
end ChowDegreeGeoNum
end GroundTheory.Heights₂.Heights.ObjectsChow
