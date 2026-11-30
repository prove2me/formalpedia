-- Prove2me | solution 1 for GlobalTheory.UCls.Det.exists_idem_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:08.793484+00:00
-- url     : https://prove2.me/submissions/e2f7490d-056a-45de-b188-c18594db5d93

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_15.hex_ec.Thm_GlobalTheory_UCls_Det_incl_algebraMap
import Theorems.hex_a4.hex_0e.Thm_GlobalTheory_UCls_Det_isUnit_of_notMem
import Theorems.hex_4c.hex_e4.Thm_GlobalTheory_UCls_Det_exists_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution {T : Type} [Fintype T] [DecidableEq T] (N : T → 𝓞 F)
    (hN : ∀ v : HeightOneSpectrum (𝓞 F), ∃ m, N m ∉ v.asIdeal) :
    ∃ (ε : T → FiniteAdeleRing (𝓞 F) F) (u : FiniteAdeleRing (𝓞 F) F),
      (∀ m v, ε m v ∈ v.adicCompletionIntegers F) ∧ (∀ v, u v ∈ v.adicCompletionIntegers F) ∧
      (∀ m m', ε m * ε m' = if m = m' then ε m else 0) ∧ u * ∑ m, ε m * algebraMap F _ (N m : F) = 1 := by
  obtain ⟨ε, u, hε, hsum⟩ := exists_idem (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F)
    (fun m v => algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N m))
    fun v => (hN v).imp fun m hm => isUnit_of_notMem v hm
  refine ⟨fun m => incl (ε m), incl u, fun m v => (ε m v).2, fun v => (u v).2, fun m m' => ?_, ?_⟩
  · rw [← map_mul, hε]
    split_ifs
    · rfl
    · exact map_zero _
  · have hsum' := congrArg incl hsum
    rw [map_mul, map_sum, map_one] at hsum'
    simp only [map_mul, incl_algebraMap] at hsum'
    exact hsum'
end GlobalTheory.UCls.Det
