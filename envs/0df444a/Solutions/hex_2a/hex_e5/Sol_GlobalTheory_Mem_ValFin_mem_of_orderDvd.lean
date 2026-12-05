-- Prove2me | solution 1 for GlobalTheory.Mem.ValFin.mem_of_orderDvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:18.936118+00:00
-- url     : https://prove2.me/submissions/86c3f3f6-35d8-4372-bb96-7642d8a5fa48

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemFieldStatement
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfOrderDvd
import Theorems.hex_ba.hex_24.Thm_GlobalTheory_Mem_Chr_finPartI_fst
import Theorems.hex_36.hex_46.Thm_GlobalTheory_Mem_ReadEx_map_finPartI
import Theorems.hex_4c.hex_33.Thm_GlobalTheory_Mem_ValFin_inf_eq_one
import Theorems.hex_26.hex_bc.Thm_GlobalTheory_T_heckeCharacter_finiteIdele_value_mem_field
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValFin
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (χ : HChar E) (M : IntermediateField ℚ ℂ), (∃ n : ℕ, 0 < n ∧ χ.OrderDvd n) → valueField χ 0 ≤ M → ∀ x, ((χ.1 x : ℂˣ) : ℂ) ∈ M := by
  intro E _ _ _ χ M hn hM x
  obtain ⟨n, hn0, hord⟩ := hn
  have hinf : ∀ k : Eˣ, ((χ.inf k : ℂˣ) : ℂ) ∈ M := fun k => by
    rw [inf_eq_one χ hn0 hord k, Units.val_one]
    exact one_mem M
  rw [← GlobalTheory.Mem.ReadEx.map_finPartI hn0 hord x]
  exact GlobalTheory.T.heckeCharacter_finiteIdele_value_mem_field E χ M hM hinf (GlobalTheory.Mem.Chr.finPartI E x) fun w => by
    rw [GlobalTheory.Mem.Chr.finPartI_fst]; rfl
