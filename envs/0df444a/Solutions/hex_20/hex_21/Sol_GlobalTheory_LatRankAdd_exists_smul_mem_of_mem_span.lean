-- Prove2me | solution 1 for GlobalTheory.LatRankAdd.exists_smul_mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:18:52.406791+00:00
-- url     : https://prove2.me/submissions/0191cd48-b950-4aa6-97e5-1e3b76b891af

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
import Theorems.hex_d2.hex_64.Thm_GlobalTheory_ScaleIntoUnitBall_scale_into


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LatRankAdd
open Module
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.LatRankAdd
theorem _root_.solution (W : Submodule (𝓞 K) V) {x : V}
    (hx : x ∈ Submodule.span K (W : Set V)) : ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ W := by
  first
  | exact @_root_.GlobalTheory.ScaleIntoUnitBall.scale_into
  | exact _root_.GlobalTheory.ScaleIntoUnitBall.scale_into
  | (apply _root_.GlobalTheory.ScaleIntoUnitBall.scale_into <;> assumption)
  | (intros; apply _root_.GlobalTheory.ScaleIntoUnitBall.scale_into <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ScaleIntoUnitBall.scale_into <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ScaleIntoUnitBall.scale_into ..)
end GlobalTheory.LatRankAdd
