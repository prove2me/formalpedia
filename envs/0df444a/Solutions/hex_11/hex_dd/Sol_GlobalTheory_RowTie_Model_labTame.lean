-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.labTame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:26.618306+00:00
-- url     : https://prove2.me/submissions/a30807dc-9131-4ae1-a8b6-e470b1f8d8fe

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_f6.hex_91.Thm_GlobalTheory_WeilDeligne_WD_inePol_wild_of_natDegree_lab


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
theorem _root_.solution : LabTame N (wdAut N A₀ τ γ) := fun k v a ha σ _ hσ =>
  haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
  WD.inePol_wild_of_natDegree_lab ha hσ
end GlobalTheory.RowTie.Model
