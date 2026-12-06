-- Prove2me | solution 1 for GlobalTheory.FlatCM.Model.idx_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:58:35.669532+00:00
-- url     : https://prove2.me/submissions/58fbfcf3-8c05-4bc5-ae98-ddff345cd925

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Theorems.hex_b9.hex_b0.Thm_P2M_GlobalTheory_FlatCM_Model__Multi_comb_int_79cfd5b95c37
import Theorems.hex_01.hex_30.Thm_GlobalTheory_FlatCM_Model_detSpan_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.Model
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]
namespace GlobalTheory.FlatCM.Model
theorem _root_.solution {m : ℕ} (b : Fin m → V) (hb : exteriorPower.ιMulti K m b ≠ 0) (c : Matrix (Fin m) (Fin m) (𝓞 K)) :
    idx K m (Submodule.span (𝓞 K) (Set.range b)) (Submodule.span (𝓞 K) (Set.range fun i => ∑ j, c i j • b j)) =
      Ideal.span {c.det} := by
  ext r
  rw [idx, detSpan_span, detSpan_span, ιMulti_comb_int, Submodule.mem_colon, Ideal.mem_span_singleton']
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h _ (Submodule.mem_span_singleton_self _))
    refine ⟨a, ?_⟩
    change algebraMap (𝓞 K) K a • algebraMap (𝓞 K) K c.det • exteriorPower.ιMulti K m b =
      algebraMap (𝓞 K) K r • exteriorPower.ιMulti K m b at ha
    rw [smul_smul, ← map_mul] at ha
    exact RingOfIntegers.ext (smul_left_injective K hb ha)
  · rintro ⟨a, rfl⟩ w hw
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine Submodule.mem_span_singleton.2 ⟨a * s, ?_⟩
    change algebraMap (𝓞 K) K (a * s) • algebraMap (𝓞 K) K c.det • exteriorPower.ιMulti K m b =
      algebraMap (𝓞 K) K (a * c.det) • algebraMap (𝓞 K) K s • exteriorPower.ιMulti K m b
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
    congr 2
    ring
end GlobalTheory.FlatCM.Model
