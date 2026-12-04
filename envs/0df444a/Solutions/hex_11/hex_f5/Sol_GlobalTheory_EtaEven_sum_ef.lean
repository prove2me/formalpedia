-- Prove2me | solution 1 for GlobalTheory.EtaEven.sum_ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:33.987833+00:00
-- url     : https://prove2.me/submissions/c8c3eec1-ac90-4592-9493-58056e57ee75

import Mathlib
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_d6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeRatioPosOfPublished
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.HeckeOne Filter Topology
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open GroundTheory.Global Complex
open GlobalTheory GlobalTheory.EtaEven
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.EtaEven
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    ∑ w ∈ aboveF (L := E) F v, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) =
      Module.finrank F E := by
  have := v.isPrime
  have := v.isMaximal
  have hfin : Fintype (v.asIdeal.primesOver (𝓞 E)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 E)).fintype
  have h := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E)
  rw [← Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 F) F (𝓞 E) E] at h
  rw [← h]
  refine Finset.sum_bij (fun w hw => ⟨w.asIdeal, w.isPrime, ⟨by rw [← mem_aboveF.1 hw]; rfl⟩⟩)
    (fun _ _ => Finset.mem_univ _) (fun a _ b _ e => HeightOneSpectrum.ext (congrArg Subtype.val e)) ?_
    (fun _ _ => rfl)
  rintro ⟨q, hq, hq'⟩ -
  refine ⟨⟨q, hq, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩, mem_aboveF.2 (HeightOneSpectrum.ext hq'.over.symm), rfl⟩
end GlobalTheory.EtaEven
