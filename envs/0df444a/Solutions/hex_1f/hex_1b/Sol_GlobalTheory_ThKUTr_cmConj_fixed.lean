-- Prove2me | solution 1 for GlobalTheory.ThKUTr.cmConj_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:01.498487+00:00
-- url     : https://prove2.me/submissions/3606e3b6-60cc-4726-804a-2d66d09beb48

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Theorems.hex_4a.hex_a1.Thm_GlobalTheory_ThKUTr_cmConj_ne_id
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
namespace GlobalTheory.ThKUTr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (a : E) : σ a = a ↔ a ∈ (algebraMap F E).range := by
  constructor
  · intro ha
    have hs : IsSimpleOrder (Subalgebra F E) :=
      Subalgebra.isSimpleOrder_of_finrank_prime F E (by rw [h.2.2.1]; exact Nat.prime_two)
    have ha' : a ∈ AlgHom.equalizer σ (AlgHom.id F E) := ha
    rcases hs.eq_bot_or_eq_top (AlgHom.equalizer σ (AlgHom.id F E)) with h0 | h0
    · rw [h0, Algebra.mem_bot] at ha'
      exact ha'
    · exfalso
      refine cmConj_ne_id h fun x => ?_
      have : x ∈ AlgHom.equalizer σ (AlgHom.id F E) := h0 ▸ Algebra.mem_top
      exact this
  · rintro ⟨b, rfl⟩
    exact σ.commutes b
end GlobalTheory.ThKUTr
