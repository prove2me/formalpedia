-- Prove2me | solution 1 for GlobalTheory.SUExt.extRep_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:56.644912+00:00
-- url     : https://prove2.me/submissions/49a06dcc-d477-40bd-94d5-fc97e69bcbef

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_41.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
import Theorems.hex_a1.hex_c4.Thm_GlobalTheory_SUExt_central_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SUExt
theorem _root_.solution {ε : Fin n → Bool} (hn : 1 ≤ n) (m : ℤ) (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (hrep : IsURepOn (SUset ε) π')
    (hc : ∀ z : ℂ, z ^ n = 1 → ∀ v, π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = z ^ m • v)
    {g : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hz : ‖z‖ = 1) (hg : z⁻¹ • g ∈ SUset ε) :
    extRep ε m π' g = z ^ m • π' (z⁻¹ • g) := by
  have h : ∃ z : ℂ, ‖z‖ = 1 ∧ z⁻¹ • g ∈ SUset ε := ⟨z, hz, hg⟩
  rw [extRep, dif_pos h]
  exact central_eq hn m π' hrep hc h.choose_spec.1 hz h.choose_spec.2 hg
end GlobalTheory.SUExt
