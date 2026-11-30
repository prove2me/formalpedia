-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.dual_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:20:39.200254+00:00
-- url     : https://prove2.me/submissions/03f59fb4-7a10-4a9f-96f8-ade820010163

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_b9.hex_69.Thm_GlobalTheory_ZH_DualLattice_dotDual_span_rows
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_ZH_DualLattice_smul_mul_smul_inv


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {G L : Matrix J J Ω} {t : Ω} (ht : t ≠ 0) (hL : L.det ≠ 0)
    (h : Submodule.span S (Set.range (t⁻¹ • G : Matrix J J Ω)) = dotDual S (Submodule.span S (Set.range L))) :
    G.det ≠ 0 ∧ Submodule.span S (Set.range (t • G⁻¹ᵀ : Matrix J J Ω)) = Submodule.span S (Set.range L) := by
  have h1 : L * (L⁻¹ᵀ)ᵀ = 1 := by rw [transpose_transpose, mul_nonsing_inv _ (Ne.isUnit hL)]
  have h2 : L⁻¹ᵀ * Lᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ (Ne.isUnit hL), transpose_one]
  rw [dotDual_span_rows S h1] at h
  have hG : G.det ≠ 0 := by
    have h3 : ∀ i, ∃ c : J → Ω, c ᵥ* (t⁻¹ • G) = L⁻¹ᵀ i := fun i => by
      obtain ⟨c, -, hc⟩ := (mem_span_rows S _ (L⁻¹ᵀ i)).1 (h.ge (Submodule.subset_span ⟨i, rfl⟩))
      exact ⟨c, hc⟩
    choose c hc using h3
    have h4 : Matrix.of c * (t⁻¹ • G) = L⁻¹ᵀ := by
      ext i j
      exact congrFun (hc i) j
    intro h0
    have h5 := congrArg det h2
    rw [← h4, det_mul, det_mul, det_smul, h0] at h5
    simp at h5
  refine ⟨hG, ?_⟩
  rw [← dotDual_span_rows S (smul_mul_smul_inv hG ht), h, dotDual_span_rows S h2]
end GlobalTheory.ZH.MinorBundle
