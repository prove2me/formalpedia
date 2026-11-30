-- Prove2me | Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
-- name    : Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:54.1188+00:00
-- url     : https://prove2.me/theorems/d118dfc8-f6a0-4cd9-b084-da61cf20f7ca
-- title:
--   Exists Multiplicative Group
-- statement:
--   Definitions and structural lemmas for Exists Multiplicative Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsMultiplicativeGroup.lean

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
namespace GlobalTheory.ZH
namespace TorusFibre
variable {k : Type} [Field k]
def trivPre (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (D : E.GtDatum G)
    (ha : IsAffine E.B.left) (j : E.ChartIdx) (hj : ⊤ ≤ E.chart j) : FibPre k where
  E := E
  G := G
  D := D
  N₀ := Out.Inh.trivLB _
  isLB := Out.Inh.trivLB_isLB _
  aff := fun _ => isAffineOpen_top _
  ch := fun _ => j
  le := fun _ => hj
end TorusFibre
namespace AbelianFibre
variable {k : Type} [Field k]
def affineCharts (E : SplitExt (Sp k)) (L : LB E.B.left) : LB E.B.left :=
  ⟨{p : E.B.left.Opens × L.ι × E.ChartIdx // IsAffineOpen p.1 ∧ p.1 ≤ L.U p.2.1 ∧ p.1 ≤ E.chart p.2.2},
    fun p => p.1.1, fun p q => res (inf_le_inf p.2.2.1 q.2.2.1) (L.g p.1.2.1 q.1.2.1)⟩
def affineChartsPull (E : SplitExt (Sp k)) (L : LB E.B.left) : ChartPull (affineCharts E L) L (𝟙 _) where
  idx p := p.1.2.1
  le p := p.2.2.1
  g y p q hp hq := gm_res (𝟙 _) y (inf_le_inf p.2.2.1 q.2.2.1) (show y ∈ p.1.1 ⊓ q.1.1 from ⟨hp, hq⟩) _
theorem affineCharts_isLB (E : SplitExt (Sp k)) {L : LB E.B.left} (hL : L.IsLB) : (affineCharts E L).IsLB := by
  refine ⟨top_le_iff.1 fun y _ => ?_, fun p => unit_ext fun y hy => ?_, fun p q r => unit_ext fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart hL y
    choose j hj using fun b => exists_chart (E.O (E.basis b)).isLB y
    have hj' : y ∈ E.chart j := by
      show y ∈ ((⨅ b, (E.O (E.basis b)).L.U (j b) : E.B.left.Opens) : Set E.B.left)
      rw [TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter.2 hj
    obtain ⟨V, hV, hy, hle⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ L.U i ⊓ E.chart j from ⟨hi, hj'⟩)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨(V, i, j), hV, fun x hx => (hle hx).1, fun x hx => (hle hx).2⟩, hy⟩
  · rw [gm_res (𝟙 _) y _ hy, map_one, (affineChartsPull E L).g y p p hy hy]
    exact gm_self hL _ y (p.2.2.1 hy)
  · rw [map_mul, gm_res (𝟙 _) y _ hy, gm_res (𝟙 _) y _ hy, gm_res (𝟙 _) y _ hy,
      (affineChartsPull E L).g y p q hy.1.1 hy.1.2, (affineChartsPull E L).g y q r hy.1.2 hy.2,
      (affineChartsPull E L).g y p r hy.1.1 hy.2]
    exact gm_cocycle hL _ y (p.2.2.1 hy.1.1) (q.2.2.1 hy.1.2) (r.2.2.1 hy.2)
def ofBundle (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (D : E.GtDatum G)
    {L : LB E.B.left} (hL : L.IsLB) : FibPre k where
  E := E
  G := G
  D := D
  N₀ := affineCharts E L
  isLB := affineCharts_isLB E hL
  aff p := p.2.1
  ch p := p.1.2.2
  le p := p.2.2.2
end AbelianFibre
namespace MonomialImmersion
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
def laurent : AddMonoidAlgebra Γ(Sp k, ⊤) X ≃+* Γ((torusFib k X).G.left, ((torusFib k X).H 1).U PUnit.unit) :=
  RingEquiv.ofBijective _ ((torusFib k X).D.coord ((torusFib k X).ch PUnit.unit) _ ((torusFib k X).aff PUnit.unit)
    ((torusFib k X).le PUnit.unit))
end MonomialImmersion
end GlobalTheory.ZH
end


