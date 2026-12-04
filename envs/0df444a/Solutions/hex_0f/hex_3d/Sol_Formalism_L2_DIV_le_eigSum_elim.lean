-- Prove2me | solution 1 for Formalism.L2.DIV.le_eigSum_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:23:41.700767+00:00
-- url     : https://prove2.me/submissions/e9e059cd-1361-4c9d-a239-ecb495dfa044

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.Col
variable {K V I I' : Type} [Field K] [AddCommGroup V] [Module K V] (a : I → Module.End K V)
  (b : I' → Module.End K V)
namespace Formalism.L2.DIV
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm (Sum.elim a b)) (hs : SplitOver (Sum.elim a b))
    (C : (I → K) → Prop) :
    eigSum a C ≤ eigSum (Sum.elim a b) (fun x => C (fun i => x (Sum.inl i))) := by
  have hc' : PairComm a := fun i j => hc (Sum.inl i) (Sum.inl j)
  have hE := eigSum_elim_le a b C
  have hE' := eigSum_elim_le a b (fun y => ¬ C y)
  have hcompl := isCompl_eigSum (op := Sum.elim a b) hc hs (fun x => C (fun i => x (Sum.inl i)))
  have hdis := disjoint_eigSum (op := a) hc' (C := C) (C' := fun y => ¬ C y) (fun x h h' => h' h)
  intro v hv
  have hv' : v ∈ eigSum (Sum.elim a b) (fun x => C (fun i => x (Sum.inl i))) ⊔
      eigSum (Sum.elim a b) (fun x => ¬ C (fun i => x (Sum.inl i))) := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨e, he, e', he', rfl⟩ := Submodule.mem_sup.mp hv'
  have he'A : e' ∈ eigSum a C := by
    have := Submodule.sub_mem _ hv (hE he)
    simpa using this
  have he'0 : e' = 0 := Submodule.disjoint_def.mp hdis e' he'A (hE' he')
  rw [he'0, add_zero]
  exact he
end Formalism.L2.DIV
