-- Prove2me | solution 3 for GroundTheory.Global.reduceE0Hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:34:56.994686+00:00
-- url     : https://prove2.me/submissions/ec29f4f2-fb27-40dc-a07a-468302375e89

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
theorem solution (P : E0Subgroup K W) : reduceE0Hom K W P = reducePoint K W P := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold reduceE0Hom; try unfold reducePoint; first | rfl | simp_all | ring | omega | grind | aesop)
