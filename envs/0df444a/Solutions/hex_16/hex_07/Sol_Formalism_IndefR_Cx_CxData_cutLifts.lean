-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.cutLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:59:36.607772+00:00
-- url     : https://prove2.me/submissions/c8021a06-ef3e-4234-96fc-8de6cb0540fd

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Theorems.hex_53.hex_12.Thm_Formalism_IndefR_Cx_eq_zero_of_range_adjoint
import Theorems.hex_b2.hex_38.Thm_Formalism_IndefR_Cx_CxData_tC_eq
import Theorems.hex_02.hex_c3.Thm_Formalism_IndefR_Cx_CxData_jL_toL
import Theorems.hex_b3.hex_dd.Thm_Formalism_IndefR_Cx_CxData_lin_mem
import Theorems.hex_a2.hex_5c.Thm_Formalism_IndefR_Cx_CxData_lin_uL_injective
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs}
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (cr : Crd A fc) (cv : CrdV A) (b : Bool) : X.CutLifts cr cv b := by
  intro hW hpos _hK hI hZ hV hR hDn hUp hA hP
  have hZk : ∀ j t k, X.uL cr b j t k ∈ LinearMap.range (LinearMap.adjoint (X.θ' j t)) :=
    fun j t k => hZ j t (Pi.single k 1)
  have hVk : ∀ j t k, X.uL cr b j t k ∈ X.goodPartComplexPoints cv b j t :=
    fun j t k => Submodule.subset_span ⟨_, hV j t (Pi.single k 1), rfl⟩
  have hinj : ∀ j t, Function.Injective (X.tC cr b j t) := by
    intro j t
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [tC_eq] at hc
    apply X.lin_uL_injective cr b hW (hpos.2.2 b) hI j t
    rw [map_zero]
    exact eq_zero_of_range_adjoint _ (lin_mem (hZk j t) c) hc
  have hle : ∀ j t, LinearMap.range (X.tC cr b j t) ≤ LinearMap.range (X.w0C b j) := by
    rintro j t _ ⟨c, rfl⟩
    rw [tC_eq]
    exact hDn j t (Submodule.mem_map_of_mem (lin_mem (hVk j t) c))
  have hspan : ∀ j t, Submodule.span ℂ (Set.range fun x : Fin ((lv (fc X.zs) b).dZ j t) → K =>
      X.jL j t (cr.toL X.zs b j t x)) ≤ LinearMap.range (lin (X.uL cr b j t)) := by
    intro j t
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨cpt Bs.v0.embedding x, (X.jL_toL cr b j t x).symm⟩
  refine ⟨fun j t => ⟨hinj j t, le_antisymm (hle j t) ?_⟩, ?_⟩
  · rw [← (hP j).2]
    refine iSup_le fun p => ?_
    intro w hw
    obtain ⟨hwp, hwr⟩ := Submodule.mem_inf.1 hw
    have h1 : LinearMap.adjoint (X.θ' j t) w ∈
        LinearMap.range (LinearMap.adjoint (X.θ' j t)) ⊓ X.goodPartComplexPoints cv b j t :=
      Submodule.mem_inf.2 ⟨⟨w, rfl⟩, hUp j t (Submodule.mem_map_of_mem hwr)⟩
    rw [← hR j t] at h1
    obtain ⟨c, hc⟩ := hspan j t h1
    have hlam := hA j t p w hw
    have hne : ((X.lam j t p Bs.v0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos.2.1 j t p Bs.v0).ne'
    refine ⟨((X.lam j t p Bs.v0 : ℝ) : ℂ)⁻¹ • c, ?_⟩
    rw [map_smul, tC_eq, hc, hlam, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro j t p x hx y
    have hx' := hx
    rw [tC_eq, ← jL_toL] at hx'
    rw [tC_eq, tC_eq, ← jL_toL, ← jL_toL]
    have hu : X.jL j t (cr.toL X.zs b j t x) ∈ LinearMap.range (LinearMap.adjoint (X.θ' j t)) := hZ j t x
    have hw : X.θ' j t (X.jL j t (cr.toL X.zs b j t x)) ∈ X.Wp j p ⊓ LinearMap.range (X.w0C b j) := by
      refine Submodule.mem_inf.2 ⟨hx', hle j t ⟨cpt Bs.v0.embedding x, ?_⟩⟩
      rw [tC_eq, jL_toL]
    have hA' := hA j t p _ hw
    have key : LinearMap.adjoint (X.θ' j t) (X.θ' j t (X.jL j t (cr.toL X.zs b j t x))) =
        ((X.lam j t p Bs.v0 : ℝ) : ℂ) • X.jL j t (cr.toL X.zs b j t x) := by
      have hm : LinearMap.adjoint (X.θ' j t) (X.θ' j t (X.jL j t (cr.toL X.zs b j t x))) -
          ((X.lam j t p Bs.v0 : ℝ) : ℂ) • X.jL j t (cr.toL X.zs b j t x) ∈
          LinearMap.range (LinearMap.adjoint (X.θ' j t)) :=
        Submodule.sub_mem _ ⟨_, rfl⟩ (Submodule.smul_mem _ _ hu)
      have h0 : X.θ' j t (LinearMap.adjoint (X.θ' j t) (X.θ' j t (X.jL j t (cr.toL X.zs b j t x))) -
          ((X.lam j t p Bs.v0 : ℝ) : ℂ) • X.jL j t (cr.toL X.zs b j t x)) = 0 := by
        rw [map_sub, map_smul, hA', sub_self]
      exact sub_eq_zero.1 (eq_zero_of_range_adjoint _ hm h0)
    rw [← LinearMap.adjoint_inner_left, key, inner_smul_left, hI j t x y, Complex.conj_ofReal]
    push_cast
    ring
end Formalism.IndefR.Cx.CxData
