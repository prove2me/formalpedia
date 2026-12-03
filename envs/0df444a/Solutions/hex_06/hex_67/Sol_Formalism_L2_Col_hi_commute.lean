-- Prove2me | solution 1 for Formalism.L2.Col.hi_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:52.507788+00:00
-- url     : https://prove2.me/submissions/8f0af4d2-9e0c-43f4-ada5-040b3e1fb10f

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (A B : LocOp S S)
    (a b : DecoSet E n ST SG → Finset (DecoSet E n ST SG))
    (hA : ∀ (φ : S.EqFun) (d : S.D), ((A.op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ (a (c.pts d)).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e)
    (hB : ∀ (φ : S.EqFun) (d : S.D), ((B.op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ (b (c.pts d)).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e)
    (h : ∀ d f, ((a d).filter fun e => f ∈ b e).card = ((b d).filter fun e => f ∈ a e).card) :
    Commute A.op B.op := by
  classical
  have key : ∀ (D : DecoSet E n ST SG) (ψ : DecoSet E n ST SG → S.V)
      (p q : DecoSet E n ST SG → Finset (DecoSet E n ST SG)) (U : Finset (DecoSet E n ST SG)),
      (∀ e ∈ p D, q e ⊆ U) →
      ∑ x ∈ p D, ∑ y ∈ q x, ψ y = ∑ y ∈ U, ((p D).filter fun e => y ∈ q e).card • ψ y := by
    intro D ψ p q U hU
    rw [Finset.sum_comm' (t' := U) (s' := fun y => (p D).filter fun e => y ∈ q e)]
    · simp only [Finset.sum_const]
    · intro x y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨⟨hx, hy⟩, hU x hx hy⟩
      · rintro ⟨⟨hx, hy⟩, -⟩
        exact ⟨hx, hy⟩
  show A.op * B.op = B.op * A.op
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext d
  rw [Module.End.mul_apply, Module.End.mul_apply]
  simp only [hA, hB, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  let U := ((a (c.pts d)).biUnion b) ∪ ((b (c.pts d)).biUnion a)
  have e1 := key (c.pts d) (fun y => (φ : S.D → S.V) (c.pts.symm y)) a b U
    (fun e he y hy => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨e, he, hy⟩))
  have e2 := key (c.pts d) (fun y => (φ : S.D → S.V) (c.pts.symm y)) b a U
    (fun e he y hy => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hy⟩))
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact Finset.sum_congr rfl fun y _ => by rw [h (c.pts d) y]
end Formalism.L2.Col
