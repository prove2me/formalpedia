-- Prove2me | solution 1 for GlobalTheory.LocGL.UnramSupport.pos_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:41.808723+00:00
-- url     : https://prove2.me/submissions/01ab9e86-d8bc-4f23-ba66-92a610f91317

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_19.hex_22.Thm_GlobalTheory_LocGL_SupportRing_pos_bas
import Theorems.hex_8c.hex_3d.Thm_GlobalTheory_LocGL_SupportRing_pos_pc_sub
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_LocGL_hasSupport_of_isSubquotient
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_SmGL_Segment_isCusp_term
import Theorems.hex_78.hex_12.Thm_GlobalTheory_SmGL_Segment_sum_term_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel
private theorem hasSupport_segment_class {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
    (hS : IsSegmentClass k Z) (Δ : Segment k) :
    HasSupport (IrrGL.rep (⟨Δ.len * Δ.d, Z Δ⟩ : IrrGL k)) Δ.ms := by
  have hd : ∑ a, (Δ.term a).1 = Δ.len * Δ.d := by
    rw [Segment.sum_term_fst]; rfl
  obtain ⟨φ, hφ⟩ := ((hS Δ Δ.start.rep Δ.start.cl_rep (stdBlocks (fun _ : Fin Δ.len => Δ.d) hd)
    (Z Δ).rep).1.1 (Z Δ).cl_rep)
  have e := segProdEquiv Δ hd
  have hsq : IsSubquotient (Z Δ).rep.ρ (prodIrr Δ.term hd) :=
    IsSubquotient.trans (IsSubquotient.of_injective φ hφ)
      (IsSubquotient.of_injective e.toIntertwiningMap fun a b h => e.toLinearEquiv.injective h)
  exact hasSupport_of_isSubquotient (Z Δ).rep.irr (fun a => Δ.isCusp_term a) hsq
end GlobalTheory.LocGL.UnramSupport
namespace GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel GlobalTheory.LocGL.SupportRing GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.LocGL.UnramSupport
namespace GlobalTheory.LocGL.UnramSupport
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL.Exponents
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.LocGL.UnramSupport
namespace GlobalTheory.LocGL.UnramSupport
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL.Exponents GlobalTheory.SmGL.Segment
end GlobalTheory.LocGL.UnramSupport
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel GlobalTheory.LocGL.SupportRing GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL.UnramSupport
theorem _root_.solution {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
    {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ} (hS : IsSegmentClass k Z) (hΨ : IsProductIso k Ψ)
    (hX : ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ) (Δ : Segment k) :
    Pos Ψ (MvPolynomial.X Δ) ∧ Pos Ψ (pc Ψ Δ.ms - MvPolynomial.X Δ) := by
  classical
  set x : IrrGL k := ⟨Δ.len * Δ.d, Z Δ⟩ with hx
  have hb : MvPolynomial.X Δ = bas Ψ x := (hX Δ).symm
  have h1 := pos_pc_sub hΨ (hasSupport_segment_class hS Δ) x.2.rep.smooth x.2.rep.irr
  rw [IrrGL.of_rep] at h1
  rw [hb]
  exact ⟨pos_bas _, h1⟩
end GlobalTheory.LocGL.UnramSupport
