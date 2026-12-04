-- Prove2me | solution 1 for GlobalTheory.hdim_zero_eq_sum_toNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:13.004535+00:00
-- url     : https://prove2.me/submissions/9c256693-f9b6-44f7-9b35-28e1e9b75efc

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_53.hex_0e.Thm_GlobalTheory_QCoh_isFiniteLength_stalk
import Theorems.hex_24.hex_5d.Thm_GlobalTheory_isNoetherian_of_locallyOfFiniteType_field
import Theorems.hex_8a.hex_d3.Thm_GlobalTheory_hdim_zero_eq_sum
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Sp k)
variable [LocallyOfFiniteType f] [CompactSpace X] {F : X.Modules} [IsFiniteQC F]
namespace GlobalTheory
theorem _root_.solution (h : suppDim F ≤ 0) {S : Finset X} (hS : support F ⊆ S) :
    letI := algebraΓOfHom f
    hdim k F 0 = ∑ x ∈ S,
      (Module.length (X.presheaf.stalk x) (F.presheaf.stalk x :)).toNat * f.residueDegree x := by
  have := isNoetherian_of_locallyOfFiniteType_field f
  refine Nat.cast_injective (R := ℕ∞) ((hdim_zero_eq_sum f h hS).trans ?_)
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_mul, ENat.coe_toNat (Module.length_ne_top_iff.2 (isFiniteLength_stalk h x))]
end GlobalTheory
