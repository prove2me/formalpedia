-- Prove2me | solution 2 for GlobalTheory.LatRankAdd.span_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:33:14.169701+00:00
-- url     : https://prove2.me/submissions/840a0fca-84c6-408a-8279-fd13fc7c5b6a

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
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
theorem solution {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
    [IsScalarTower (𝓞 K) K V'] (q : V →ₗ[K] V') (W : Submodule (𝓞 K) V) :
    Submodule.span K ((W.map (q.restrictScalars (𝓞 K)) : Submodule (𝓞 K) V') : Set V')
      = (Submodule.span K (W : Set V)).map q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
