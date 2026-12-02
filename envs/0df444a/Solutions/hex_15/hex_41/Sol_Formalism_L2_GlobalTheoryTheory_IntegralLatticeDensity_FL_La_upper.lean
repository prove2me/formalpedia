-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.La_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:35.259119+00:00
-- url     : https://prove2.me/submissions/8384b3c3-638f-416c-9aa0-568378031d75

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_d1.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_embT_K
import Theorems.hex_10.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_isIntegral_iff_mem
import Theorems.hex_c7.hex_5f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_YY_upper
import Theorems.hex_4b.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_intK
import Theorems.hex_65.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_lam_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits MeasureTheory
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
theorem _root_.solution {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (hA : admitted D N N' L L')
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) :
    ∃ M : ℤ, M ≠ 0 ∧ La D (tor0 D cc δ) L L' ≤ (Phi D (N := N) (N' := N') (δ / M)).range := by
  obtain ⟨M, hM, hY⟩ := YY_upper D L L' hA.2.2.1 hA.2.2.2
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  refine ⟨M, hM, ?_⟩
  show AddSubgroup.closure _ ≤ _
  rw [AddSubgroup.closure_le]
  rintro _ ⟨w, hw, A, hA', rfl⟩
  obtain ⟨c, -, rfl⟩ := lam_mem D cc δ w hw
  have hint : ∀ i j, IsIntegral ℤ ((M : D.host.E) * (((c : D.host.K) : D.host.E) * A i j)) := by
    intro i j
    have h1 := (intK D c).mul (hY A hA' i j)
    rwa [mul_left_comm] at h1
  choose B hB using fun i j => RingHom.mem_range.1 ((isIntegral_iff_mem D _).2 (hint i j))
  refine ⟨B, ?_⟩
  funext τ i j
  have hB' : ((B i j : 𝓞 D.host.E) : D.host.E) =
      (M : D.host.E) * (((c : D.host.K) : D.host.E) * A i j) := hB i j
  show δ / M * embT D τ ((B i j : 𝓞 D.host.E) : D.host.E) =
    δ * D.host.φ₀ ((c : D.host.K) : D.host.E) * embT D τ (A i j)
  rw [hB', map_mul, map_mul, map_intCast, embT_K D τ _ (SetLike.coe_mem (c : D.host.K))]
  field_simp
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
