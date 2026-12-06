-- Prove2me | solution 1 for GlobalTheory.Mem.R3.plEq_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:18.039759+00:00
-- url     : https://prove2.me/submissions/b3674e4d-0e61-4c13-bad9-94d780bbd654

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_56.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemHeightOneSpectrumIffAdditiveValuationPos
import Theorems.hex_fe.hex_98.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_apply
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_a9.hex_63.Thm_GlobalTheory_Mem_R3_additiveValuation_conjugatePlace_eq_star
import Theorems.hex_4b.hex_4a.Thm_GlobalTheory_Mem_R3_mem_heightOneSpectrum_iff_additiveValuation_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
open Formalism.BasicNotions.DV
theorem solution (D : D7) (w : D.what₂.places.Pl) :
    D.plEq (D.what₂.places.conj w) = Formalism.DivisionValues.conjPl (D.plEq w) := by
  apply HeightOneSpectrum.ext
  ext x
  have key : ∀ y : 𝓞 D.what₂.LL, y ∈ (D.plEq (D.what₂.places.conj w)).asIdeal ↔
      Formalism.DivisionValues.cO D.what₂.LL y ∈ (D.plEq w).asIdeal := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · rw [mem_heightOneSpectrum_iff_additiveValuation_pos _ y hy, mem_heightOneSpectrum_iff_additiveValuation_pos _ _ ((map_ne_zero_iff _ (Formalism.DivisionValues.cO D.what₂.LL).injective).2 hy),
        additiveValuation_conjugatePlace_eq_star, Formalism.DivisionValues.ValuationRepresentative.cO_apply]
  rw [key]
  change _ ↔ x ∈ (D.plEq w).asIdeal.map (Formalism.DivisionValues.cO D.what₂.LL)
  rw [Ideal.mem_map_of_equiv]
  constructor
  · intro h
    exact ⟨_, h, Formalism.DivisionValues.ValuationRepresentative.cO_cO x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [Formalism.DivisionValues.ValuationRepresentative.cO_cO]
