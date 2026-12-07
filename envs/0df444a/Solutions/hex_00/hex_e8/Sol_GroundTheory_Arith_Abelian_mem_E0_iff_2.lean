-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.mem_E0_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:21.789574+00:00
-- url     : https://prove2.me/submissions/2994ec7c-5c7f-4eef-b6d8-0d9bb1dabc0c

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic]
variable [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
theorem solution (P : (curveK K W).Point) : P ∈ E0 K W ↔ P ∈ E0Set K W := by 
  exact Iff.rfl
