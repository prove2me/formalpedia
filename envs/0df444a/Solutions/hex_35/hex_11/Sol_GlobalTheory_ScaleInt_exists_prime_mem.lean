-- Prove2me | solution 1 for GlobalTheory.ScaleInt.exists_prime_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:52.015842+00:00
-- url     : https://prove2.me/submissions/bdd7d235-efad-48dc-8a37-c750471884fa

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultiple
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelAt
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReadingStatement
import Definitions.hex_1f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitScalarSmulCoreIntegralAdelicFormPlaces
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_KeyRoot_Descent_field
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScaleInt
namespace GlobalTheory.ScaleInt
theorem _root_.solution {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ ((p : ℕ) : 𝓞 K) ∈ la.asIdeal := by
  have : Finite (𝓞 K ⧸ la.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot la.asIdeal la.ne_bot
  have : la.asIdeal.IsMaximal := la.isMaximal
  let _ : Field (𝓞 K ⧸ la.asIdeal) := Ideal.Quotient.field _
  refine ⟨ringChar (𝓞 K ⧸ la.asIdeal), CharP.char_is_prime (𝓞 K ⧸ la.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar
end GlobalTheory.ScaleInt
