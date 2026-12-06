-- Prove2me | solution 1 for GlobalTheory.ShortBlock.inZh_append
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:22:07.781051+00:00
-- url     : https://prove2.me/submissions/2af4d3ba-50b6-41d4-8511-7ff5b8ec9bbc

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_61.hex_b9.Thm_GlobalTheory_ShortBlock_inZh_row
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {n₁ n₂ : ℕ} {Λ₁ : GenLat E n₁} {Λ₂ : GenLat E n₂} {N : ℕ} {T : Over Xo.X}
    {a₁ : Fin n₁ → (T ⟶ Xo.univ.t.G)} {a₂ : Fin n₂ → (T ⟶ Xo.univ.t.G)}
    (h₁ : InZh Xo Λ₁ N a₁) (h₂ : InZh Xo Λ₂ N a₂) : InZh Xo (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) N (Fin.append a₁ a₂) := by
  have h₁' := h₁
  have h₂' := h₂
  unfold InZh at *
  refine ⟨?_, ?_⟩
  · intro b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · rw [Fin.append_left]; exact h₁.1 j
    · rw [Fin.append_right]; exact h₂.1 j
  · intro mu hmu cm hcm i
    rw [List.prod_ofFn, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have e1 : ∏ j : Fin n₁, a₁ j ≫ Xo.univ.t.act.act (cm i (Fin.castAdd n₂ j)) = 1 := by
      refine inZh_row h₁' (fun j => mu i (Fin.castAdd n₂ j)) ?_ (fun j => cm i (Fin.castAdd n₂ j)) (fun j => hcm i _)
      intro v hv
      have hv' : (Fin.append v 0 : Fin (n₁ + n₂) → E) ∈ (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).La := by
          unfold BlockLatticeAdmissibility.blockLat
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩
          · rw [Submodule.mem_comap]
            convert hv using 1
            funext j
            simp [LinearMap.funLeft_apply, Fin.append_left]
          · rw [Submodule.mem_comap]
            convert Λ₂.La.zero_mem using 1
            funext j
            simp [LinearMap.funLeft_apply, Fin.append_right]
      have hm := hmu _ hv'
      unfold stdLat at hm
      rw [Submodule.mem_pi] at hm
      have hi := hm i (Set.mem_univ _)
      convert hi using 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    have e2 : ∏ j : Fin n₂, a₂ j ≫ Xo.univ.t.act.act (cm i (Fin.natAdd n₁ j)) = 1 := by
      refine inZh_row h₂' (fun j => mu i (Fin.natAdd n₁ j)) ?_ (fun j => cm i (Fin.natAdd n₁ j)) (fun j => hcm i _)
      intro v hv
      have hv' : (Fin.append 0 v : Fin (n₁ + n₂) → E) ∈ (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).La := by
          unfold BlockLatticeAdmissibility.blockLat
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩
          · rw [Submodule.mem_comap]
            convert Λ₁.La.zero_mem using 1
            funext j
            simp [LinearMap.funLeft_apply, Fin.append_left]
          · rw [Submodule.mem_comap]
            convert hv using 1
            funext j
            simp [LinearMap.funLeft_apply, Fin.append_right]
      have hm := hmu _ hv'
      unfold stdLat at hm
      rw [Submodule.mem_pi] at hm
      have hi := hm i (Set.mem_univ _)
      convert hi using 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [e1, e2, _root_.one_mul]
