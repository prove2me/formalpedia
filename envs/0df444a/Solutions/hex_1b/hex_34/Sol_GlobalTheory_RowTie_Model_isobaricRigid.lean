-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.isobaricRigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:12.931493+00:00
-- url     : https://prove2.me/submissions/712a8021-dcb3-46fa-833b-510cf97d855d

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_23.hex_e2.Thm_GlobalTheory_RowTie_Model_infinite_places
import Theorems.hex_d2.hex_13.Thm_GlobalTheory_RowTie_Model_ev_inj
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_RowTie_Model_twSum_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om)
namespace GlobalTheory.RowTie.Model
theorem _root_.solution : IsobaricRigid N (wdAut N A₀ τ γ) := by
  intro L L' _ _ h
  haveI : Infinite (PlE H) := infinite_places H.E
  obtain ⟨w, hw⟩ := h.exists
  have h1 := (twSum_spec N A₀ τ γ w L).2
  rw [hw, (twSum_spec N A₀ τ γ w L').2, Multiset.coe_eq_coe] at h1
  exact ((List.map_perm_map_iff (ev_inj w)).1 h1).symm
end GlobalTheory.RowTie.Model
