-- Prove2me | solution 1 for PI.OmLocU.smul_mem_HO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:27:35.240838+00:00
-- url     : https://prove2.me/submissions/b9cce172-0601-4381-8eec-36eb9cb9045d

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_5a.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_VolSqMulIndex
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_1e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermZeroRight
import Theorems.hex_0a.hex_14.Thm_PI_OmLocU_oev_smul
import Theorems.hex_bc.hex_bb.Thm_PI_OmLocU_mem_HO
import Theorems.hex_d0.hex_fd.Thm_PI_VolStabSW_coe_hermSMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.VolStabSW
  PI.VolStabSW.SdUniqW PI.VolStabSW.LatFactsW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU
theorem _root_.solution {a : ℕ} {s : Fv F v} (hs : s ∈ v.adicCompletionIntegers F)
    {S : HermR (Fv F v) σ a} (hS : S ∈ HO σ v a) : s • S ∈ HO σ v a := by
  rw [mem_HO] at hS ⊢
  intro i j
  rw [coe_hermSMul, Matrix.smul_apply]
  exact oev_smul v hs (hS i j)
end PI.OmLocU
