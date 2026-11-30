-- Prove2me | solution 1 for GlobalTheory.TraceClasses.form_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:25.674966+00:00
-- url     : https://prove2.me/submissions/8a02c2d6-ad25-42da-b79a-ea0184a8b7d7

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_TraceClasses_exists_finite_decomp
import Theorems.hex_55.hex_4f.Thm_GlobalTheory_TraceClasses_exists_infinite_decomp
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_TraceClasses_form_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_fb.hex_ab.Thm_GlobalTheory_QuadSymbol_normTheorem
import Theorems.hex_8c.hex_2b.Thm_GlobalTheory_QuadSymbol_toUnits_mem_normGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}
variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (e : Module.Basis (Fin 2) K L) (h0 : e 0 = 1) {d : K} (h1 : e 1 * e 1 = algebraMap K L d)
include h0 h1
namespace GlobalTheory.TraceClasses
theorem _root_.solution (t : Kˣ)
    (hf : ∀ v : HeightOneSpectrum (𝓞 F),
      IsValue (1 ⊗ₜ d) (1 ⊗ₜ (t : K) : v.adicCompletion F ⊗[F] K))
    (hi : ∀ v : InfinitePlace F, IsValue (1 ⊗ₜ d) (1 ⊗ₜ (t : K) : v.Completion ⊗[F] K)) :
    IsValue d (t : K) := by
  obtain ⟨ψ, g1, gb, -⟩ := exists_finite_decomp F K
  obtain ⟨χ, k1, kb⟩ := exists_infinite_decomp F K
  have := (normTheorem K L t).2 ⟨fun w => (mem_normGroup_iff_form e h0 h1).2 (by
      have := (form_iff (ψ _) (g1 _) (gb _) d _).1 (hf _) ⟨w, rfl⟩
      rwa [g1] at this), fun w => (mem_normGroup_iff_form e h0 h1).2 (by
      have := (form_iff (χ _) (k1 _) (kb _) d _).1 (hi _) ⟨w, rfl⟩
      rwa [k1] at this)⟩
  exact (mem_normGroup_iff_form e h0 h1).1 (toUnits_mem_normGroup K this)
end GlobalTheory.TraceClasses
