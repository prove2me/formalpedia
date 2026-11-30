-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.polesFin_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:54:46.401135+00:00
-- url     : https://prove2.me/submissions/4d5a3d64-0bb7-494e-b57f-93b0aecadcab

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_5e.hex_9a.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_pow_smul_mem_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution {x x' : W.DD T} (h : Formalism.MainNotions.CrystallineLiftingInputs.PolesFin W T x)
    (h' : Formalism.MainNotions.CrystallineLiftingInputs.PolesFin W T x') : Formalism.MainNotions.CrystallineLiftingInputs.PolesFin W T (x + x') := by
  obtain ⟨k₁, k₁', h₁⟩ := h
  obtain ⟨k₂, k₂', h₂⟩ := h'
  refine ⟨max k₁ k₂, max k₁' k₂', ?_⟩
  have e₁ := Finset.prod_range_mul_prod_Ico (Formalism.MainNotions.LiftingTheory.pk W) (le_max_left k₁ k₂)
  have e₂ := Finset.prod_range_mul_prod_Ico (Formalism.MainNotions.LiftingTheory.pk W) (le_max_right k₁ k₂)
  rw [smul_add]
  refine (W.N T).add_mem ?_ ?_
  · rw [← e₁]; exact pow_smul_mem_mul (W.N T) (le_max_left _ _) h₁
  · rw [← e₂]; exact pow_smul_mem_mul (W.N T) (le_max_right _ _) h₂
end Formalism.MainNotions.RamifiedCoefficientChains.S9
