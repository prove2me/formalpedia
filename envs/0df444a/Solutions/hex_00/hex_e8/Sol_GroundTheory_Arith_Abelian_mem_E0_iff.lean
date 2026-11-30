-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mem_E0_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:04.71184+00:00
-- url     : https://prove2.me/submissions/3e6e80c2-62dc-49bd-b2cf-3120c4c2e9bd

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (P : (curveK K W).Point) : P ∈ E0 K W ↔ P ∈ E0Set K W := Iff.rfl
end GroundTheory.Arith.Abelian
