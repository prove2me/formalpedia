-- Prove2me | solution 1 for GlobalTheory.StdCharUnique.existsUnique_isStdChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:22.019749+00:00
-- url     : https://prove2.me/submissions/9d4a2c8c-3039-46cf-81d3-8d2f39eb2920

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Theorems.hex_91.hex_69.Thm_GlobalTheory_StdCharUnique_traceInf_add
import Theorems.hex_91.hex_80.Thm_GlobalTheory_StdCharUnique_continuous_traceInf
import Theorems.hex_41.hex_38.Thm_GlobalTheory_StdCharUnique_traceInf_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_StdAdelicChar_eq_of_psiInf_eq
import Theorems.hex_19.hex_71.Thm_GlobalTheory_StdAdelicChar_exists_char_of_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
open GlobalTheory GlobalTheory.StdCharUnique
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.StdCharUnique
theorem _root_.solution : ∃! ψ₀ : AddChar (AF F) ℂ, IsStdChar F ψ₀ := by
  let L : Ainf F →+ ℂ := AddMonoidHom.mk' (fun x => (traceInf F x : ℂ)) fun a b => by
    rw [traceInf_add, Complex.ofReal_add]
  obtain ⟨ψ, h1, h2⟩ := GlobalTheory.StdAdelicChar.exists_char_of_trace F L
    (Complex.continuous_ofReal.comp (continuous_traceInf F)) fun x => by
      show ((traceInf F (algebraMap F (Ainf F) x) : ℝ) : ℂ) = _
      rw [traceInf_algebraMap, Complex.ofReal_ratCast]
  have hψ : IsStdChar F ψ := ⟨h1, fun x => by
    rw [h2, stdInf]
    congr 1
    show _ * ((traceInf F x : ℝ) : ℂ) = _
    push_cast
    ring⟩
  exact ⟨ψ, hψ, fun ψ' h' => GlobalTheory.StdAdelicChar.eq_of_psiInf_eq h'.1 hψ.1
    fun x => (h'.2 x).trans (hψ.2 x).symm⟩
end GlobalTheory.StdCharUnique
