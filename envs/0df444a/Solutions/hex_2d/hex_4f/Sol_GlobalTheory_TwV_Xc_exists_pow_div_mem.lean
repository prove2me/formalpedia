-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.exists_pow_div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:52:21.519047+00:00
-- url     : https://prove2.me/submissions/6b831d4e-4e88-48fd-b5e9-3136c96b875c

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsFurther
import Definitions.hex_51.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatticeSmulMemOfAgreeAwayFromPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
open Matrix
namespace GlobalTheory.TwV.Xc
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) {D : ℕ} (hD : 0 < D) :
    ∃ m : ℕ, ∀ c : 𝓞 F, c ∈ w.asIdeal ^ m →
      algebraMap F (w.adicCompletion F) (c : F) / (D : w.adicCompletion F) ∈ w.adicCompletionIntegers F := by
  have hD0 : (D : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  set L := WithZero.log (w.intValuation (D : 𝓞 F))
  refine ⟨(-L).toNat, fun c hc => ?_⟩
  have h1 := (HeightOneSpectrum.intValuation_le_pow_iff_mem w c _).2 hc
  have h2 : WithZero.exp (-(((-L).toNat : ℕ) : ℤ)) ≤ w.intValuation (D : 𝓞 F) := by
    rw [← WithZero.exp_log (HeightOneSpectrum.intValuation_ne_zero w _ hD0), WithZero.exp_le_exp]
    have := Int.self_le_toNat (-L)
    omega
  have hc' : w.intValuation c ≤ w.intValuation (D : 𝓞 F) := h1.trans h2
  have hDw : (D : w.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
  have e1 : Valued.v (algebraMap F (w.adicCompletion F) (c : F)) = w.intValuation c := by
    rw [Formalism.UG.P.levelaf_valued_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
  have e2 : Valued.v (D : w.adicCompletion F) = w.intValuation (D : 𝓞 F) := by
    rw [← map_natCast (algebraMap F (w.adicCompletion F)), Formalism.UG.P.levelaf_valued_algebraMap,
      ← map_natCast (algebraMap (𝓞 F) F), HeightOneSpectrum.valuation_of_algebraMap]
  rw [e1, e2]
  exact div_le_one_of_le₀ hc' zero_le'
end GlobalTheory.TwV.Xc
