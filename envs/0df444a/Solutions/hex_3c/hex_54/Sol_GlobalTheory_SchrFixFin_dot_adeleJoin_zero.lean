-- Prove2me | solution 1 for GlobalTheory.SchrFixFin.dot_adeleJoin_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:15:59.580471+00:00
-- url     : https://prove2.me/submissions/67063cfb-eed9-445b-831a-1e0d367afe57

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupAddCharDotProductTrivialOnCompactStatement
import Definitions.hex_61.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrFixFin
variable {F : Type} [Field F] [NumberField F]
theorem solution {κ : Type} [Fintype κ] (v : κ → AdeleRing (𝓞 F) F) (y : κ → FiniteAdeleRing (𝓞 F) F) :
    v ⬝ᵥ GlobalTheory.WeilCont.adeleJoin F 0 y = ((0 : InfiniteAdeleRing F), (fun i => (v i).2) ⬝ᵥ y) := by
  have h0 : (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm 0 = 0 := map_zero _
  simp only [dotProduct, GlobalTheory.WeilCont.adeleJoin, Pi.zero_apply, h0]
  refine Prod.ext ?_ ?_
  · show (∑ x, ((show InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F from v x) *
        ((0 : InfiniteAdeleRing F), y x))).1 = 0
    rw [Prod.fst_sum]
    apply Finset.sum_eq_zero
    intro x _
    show (v x).1 * (0 : InfiniteAdeleRing F) = 0
    exact mul_zero _
  · show (∑ x, ((show InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F from v x) *
        ((0 : InfiniteAdeleRing F), y x))).2 = ∑ x, (v x).2 * y x
    rw [Prod.snd_sum]
    rfl
