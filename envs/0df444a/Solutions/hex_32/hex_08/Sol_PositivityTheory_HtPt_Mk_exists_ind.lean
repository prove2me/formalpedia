-- Prove2me | solution 1 for PositivityTheory.HtPt.Mk.exists_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:14:56.078167+00:00
-- url     : https://prove2.me/submissions/7d3bb7be-11ac-4aa2-9995-b4f21aedf5c7

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_8a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHomStatement
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ResFiniteOpenBtOrder
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
variable (hE : type_of% @GlobalTheory.T.exists_base_change_group)
include hE
omit hE
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution {R T H : Type} [CommRing R] [CommGroup T] [CommGroup H] (K : Subgroup T) (A : Subalgebra R (K → R))
    (hA : ∀ f ∈ A, ∀ t, (fun h => f (t * h)) ∈ A) (α : H →* T) (g : H → R)
    (hg : ∀ h₀, ∃ a ∈ A, ∀ (h : H) (hh : α h ∈ K), a ⟨α h, hh⟩ = g (h₀ * h)) :
    ∃ f ∈ indOrder K.subtype A, ∀ h, f (α h) = g h := by
  have key : ∀ q : T ⧸ K, ∃ r : T, (QuotientGroup.mk r : T ⧸ K) = q ∧ ∃ a ∈ A,
      ∀ (h : H) (hh : r⁻¹ * α h ∈ K), a ⟨r⁻¹ * α h, hh⟩ = g h := by
    intro q
    by_cases hq : ∃ h₀, (QuotientGroup.mk (α h₀) : T ⧸ K) = q
    · obtain ⟨h₀, h0⟩ := hq
      obtain ⟨a, ha, hag⟩ := hg h₀
      refine ⟨α h₀, h0, a, ha, fun h hh => ?_⟩
      have := hag (h₀⁻¹ * h) (by simpa using hh)
      simpa using this
    · refine ⟨q.out, q.out_eq, 0, A.zero_mem, fun h hh => (hq ⟨h, ?_⟩).elim⟩
      rw [← QuotientGroup.eq.2 hh]
      exact q.out_eq
  choose r hr a ha hag using key
  have hm : ∀ t : T, (r (QuotientGroup.mk t))⁻¹ * t ∈ K := fun t => QuotientGroup.eq.1 (hr _)
  refine ⟨fun t => a (QuotientGroup.mk t) ⟨_, hm t⟩, fun t => ?_, fun h => hag _ h _⟩
  have := hA _ (ha (QuotientGroup.mk t)) ⟨_, hm t⟩
  convert this using 1
  funext k
  have e : (QuotientGroup.mk (t * K.subtype k) : T ⧸ K) = QuotientGroup.mk t :=
    QuotientGroup.mk_mul_of_mem t k.2
  have gen : ∀ (q q' : T ⧸ K) (e : q = q') (x : T) (h : (r q)⁻¹ * x ∈ K) (h' : (r q')⁻¹ * x ∈ K),
      a q ⟨_, h⟩ = a q' ⟨_, h'⟩ := by
    intro q q' e x h h'
    subst e; rfl
  refine (gen _ _ e _ (hm _) (by rw [← e]; exact hm _)).trans ?_
  congr 1
  apply Subtype.ext
  exact (_root_.mul_assoc _ _ _).symm
end PositivityTheory.HtPt.Mk
