-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.Resize.seedW_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:11:47.403479+00:00
-- url     : https://prove2.me/submissions/724c97a5-3eca-472e-a6b1-4c9db902e210

import Mathlib
import Definitions.hex_19.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedCoefficientFieldInComplex
import Definitions.hex_24.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_W1idxUnionW1jwFinite
import Definitions.hex_38.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteNonzeroIndexPlacesReferenceTuple
import Theorems.hex_5b.hex_4b.Thm_GlobalTheory_Mem_R3_Rw_Resize_exists_gens_LLC
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_Mem_R3_Rw_Resize_finite_nonzeroIndexPlaces_referenceTuple
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Resize
variable {B : Base}
variable {f : Top.Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.R3.Rw.Resize
theorem _root_.solution {K : Ctx} {P : Pre} {f : Top.Fr P} {F F₀ : IntermediateField ℚ ℂ} {X : PreX P}
    (h : SeedW K P f F F₀ X Set.univ ⊤) : ∃ (S : Finset ℕ) (S₂ : Finset ℂ), (∀ z ∈ S₂, IsAlgebraic ℚ z) ∧
      SeedW K P f F F₀ X (S : Set ℕ) (IntermediateField.adjoin ℚ (S₂ : Set ℂ)) := by
  obtain ⟨B₀, f₀, T₀, w₀, Z₀, hX₀, Wt₀, z₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, -⟩ := h
  obtain ⟨S₂, hS₂, hL⟩ := exists_gens_LLC B₀
  have hfin := (finite_nonzeroIndexPlaces_referenceTuple w₀ Z₀ hX₀ Wt₀ z₀ a10).image B₀.places.resChar
  refine ⟨hfin.toFinset, S₂, hS₂, B₀, f₀, T₀, w₀, Z₀, hX₀, Wt₀, z₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun v hv => ?_, hL⟩
  rw [Set.Finite.coe_toFinset]
  exact ⟨v, hv, rfl⟩
end GlobalTheory.Mem.R3.Rw.Resize
