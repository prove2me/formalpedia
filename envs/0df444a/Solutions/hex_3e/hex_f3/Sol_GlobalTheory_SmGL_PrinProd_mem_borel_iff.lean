-- Prove2me | solution 1 for GlobalTheory.SmGL.PrinProd.mem_borel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:18.629665+00:00
-- url     : https://prove2.me/submissions/03e0bed1-d6d0-41ec-9a56-7f2c79b2441a

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_SmGL_PrinProd_eSt_inl
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_SmGL_PrinProd_eSt_inr
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_SmGL_Stages_pr_fst
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_SmGL_Stages_pr_snd
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel
import Theorems.hex_06.hex_9a.Thm_GlobalTheory_SmGL_mem_parab_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace GlobalTheory.SmGL.PrinProd
theorem _root_.solution (q : midPar k r t) :
    (q : GL (Fin (r + t)) k) ∈ parab k (points (Fin (r + t))) ↔ sndB q ∈ parab k (points (Fin t)) := by
  constructor
  · intro h
    refine (mem_borel _).2 fun i j hij => ?_
    show ((Stages.pr (eSt r t) (incl q)).2 : Matrix (Fin t) (Fin t) k) i j = 0
    rw [Stages.pr_snd, eSt_inr, eSt_inr]
    exact (mem_borel _).1 h _ _ (by rw [Fin.lt_def, Fin.coe_natAdd, Fin.coe_natAdd]; have := Fin.lt_def.1 hij; omega)
  · intro h
    have h1 : twoBlockParabolicFirstBlock k r t (incl q) ∈ parab k (points (Fin r)) := (mem_midPar r t (incl q)).1 q.2
    refine (mem_borel _).2 fun a b hab => ?_
    obtain ⟨a | a, rfl⟩ := (eSt r t).surjective a <;> obtain ⟨b | b, rfl⟩ := (eSt r t).surjective b
    · have := (mem_borel _).1 h1 a b (by rw [eSt_inl, eSt_inl, Fin.lt_def, Fin.coe_castAdd, Fin.coe_castAdd] at hab; exact Fin.lt_def.2 hab)
      rwa [twoBlockParabolicFirstBlock, MonoidHom.comp_apply, MonoidHom.coe_fst, Stages.pr_fst] at this
    · exfalso
      rw [eSt_inl, eSt_inr, Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd] at hab
      omega
    · exact (mem_parab_two k).1 (incl q).2 a b
    · have := (mem_borel _).1 h a b (by rw [eSt_inr, eSt_inr, Fin.lt_def, Fin.coe_natAdd, Fin.coe_natAdd] at hab; exact Fin.lt_def.2 (by omega))
      rwa [sndB, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_snd, Stages.pr_snd] at this
end GlobalTheory.SmGL.PrinProd
