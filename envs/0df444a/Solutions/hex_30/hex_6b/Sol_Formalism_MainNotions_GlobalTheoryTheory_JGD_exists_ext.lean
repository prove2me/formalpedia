-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JGD.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:39:04.532276+00:00
-- url     : https://prove2.me/submissions/e1e9c6ec-4296-423e-985b-a18ab96662f3

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JGD
open Matrix NumberField
namespace Formalism.MainNotions.GlobalTheoryTheory.JGD
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (ι' : F →+* ℝ) : ∃ τ : E →+* ℂ, ∀ a, τ (algebraMap F E a) = ((ι' a : ℝ) : ℂ) := by
  letI : Algebra F ℂ := (Complex.ofRealHom.comp ι').toAlgebra
  exact ⟨(IsAlgClosed.lift : E →ₐ[F] ℂ).toRingHom, fun a => (IsAlgClosed.lift : E →ₐ[F] ℂ).commutes a⟩
end Formalism.MainNotions.GlobalTheoryTheory.JGD
