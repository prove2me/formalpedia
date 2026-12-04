-- Prove2me | solution 1 for Formalism.IndefR.Links.scal_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:35:38.263453+00:00
-- url     : https://prove2.me/submissions/d9ac9416-e7c9-4c0a-b6a6-baf46640bba3

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Theorems.hex_e6.hex_61.Thm_Formalism_IndefR_Links_exists_val
import Theorems.hex_12.hex_1c.Thm_Formalism_IndefR_Links_RealDat_base_eigenvalue_unique
import Theorems.hex_e6.hex_5f.Thm_Formalism_IndefR_Links_RealDat_eigOff_unique
import Theorems.hex_99.hex_1a.Thm_Formalism_IndefR_Links_RealDat_part_at_of_scalar_update
import Theorems.hex_19.hex_71.Thm_Formalism_IndefR_Links_RealDat_similarity_of_scalar_update
import Theorems.hex_30.hex_2e.Thm_Formalism_IndefR_Links_RealDat_subspaces_of_scalar_update
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
open Classical
namespace Formalism.IndefR.Links
theorem _root_.solution (R : RealDat D A Ks) : ∃ kap lam, (R.upd6 kap lam).IsScal F := by
  choose l0 h0 h0' using fun i t p => exists_val (p := R.Eig0 i t p) RealDat.base_eigenvalue_unique (Real.exp ((F.Zsc (R.toCx F).zs).l6m i))
  choose l1 h1 h1' using fun i p v => exists_val (p := R.EigOff F i p v) RealDat.eigOff_unique (Real.exp ((F.Zsc (R.toCx F).zs).l6m i))
  let lam : Fin D.R.m → T → A.fam.base.Ix → InfinitePlace D.what₂.LL → ℝ := fun i t p v => if v = A.v0 then l0 i t p else l1 i p v
  let R1 := R.upd6 R.kap lam
  obtain ⟨kap, hk, -⟩ := exists_val (p := fun κ => Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp R1.lamN κ ∧
      ∃ t p, R.EEp p ≠ ⊥ ∧ ∏ j ∈ Finset.Icc 1 D.R.m, R1.lamN t j p ≠ 0) (fun κ κ' h h' => by
    obtain ⟨t, p, hp, hne⟩ := h.2
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    have := (h.1 t p x hx).symm.trans (h'.1 t p x hx)
    have h2 : κ * ∏ j ∈ Finset.Icc 1 D.R.m, R1.lamN t j p = κ' * ∏ j ∈ Finset.Icc 1 D.R.m, R1.lamN t j p := by
      exact_mod_cast smul_left_injective ℂ hx0 this
    exact mul_right_cancel₀ hne h2) 1
  refine ⟨kap, lam, fun i t p l hp hl => ?_, fun κ h h' => hk κ ⟨h, h'⟩, fun b i p v l hv hp hb he => ?_, fun i t p hp => ?_,
    fun i p v hv hp => ?_, fun i t p v hv => ?_⟩
  · exact (if_pos rfl).trans (h0 i t p l ⟨hp, hl⟩)
  · exact (if_neg hv).trans (h1 i p v l ⟨b, (RealDat.part_at_of_scalar_update _ _ _ _ _ _).1 hp,
      hb.imp id fun hn hh => hn ((RealDat.part_at_of_scalar_update _ _ _ _ _ _).2 hh), (RealDat.similarity_of_scalar_update _ _ _ _ _ _ _).1 he⟩)
  · rw [RealDat.subspaces_of_scalar_update]
    exact (if_pos rfl).trans (h0' i t p fun l hl => hl.1 hp)
  · rw [RealDat.subspaces_of_scalar_update]
    exact (if_neg hv).trans (h1' i p v fun l hl => by
      obtain ⟨b, hb, -⟩ := hl
      exact hp b ((RealDat.part_at_of_scalar_update _ _ _ _ _ _).2 hb))
  · exact (if_neg hv).trans (if_neg hv).symm
end Formalism.IndefR.Links
