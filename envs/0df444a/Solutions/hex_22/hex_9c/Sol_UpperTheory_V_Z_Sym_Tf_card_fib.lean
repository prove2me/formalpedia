-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.card_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:11:45.780692+00:00
-- url     : https://prove2.me/submissions/13a76777-59a9-4a7f-b022-90eb06cb5d32

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Γ Y V : Type} [Group Γ] [MulAction Γ Y] [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution (H : Subgroup Γ) (b : orbitRel.Quotient H Y) :
    Nat.card {a : orbitRel.Quotient Γ Y × (Γ ⧸ H) // (Quotient.mk'' (a.2.out⁻¹ • a.1.out) : orbitRel.Quotient H Y) = b} =
      H.relIndex (stabilizer Γ b.out) := by
  classical
  set y0 := b.out with hy0
  set O0 : orbitRel.Quotient Γ Y := Quotient.mk'' y0 with hO0
  obtain ⟨t, ht⟩ : ∃ t : Γ, t • y0 = O0.out := by
    have h1 : (orbitRel Γ Y) O0.out y0 := Quotient.exact' (Quotient.out_eq' O0)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
    exact h1
  have hbq : (Quotient.mk'' y0 : orbitRel.Quotient H Y) = b := Quotient.out_eq' b
  have hinv : ∀ s : stabilizer Γ y0, (s : Γ)⁻¹ • y0 = y0 := fun s =>
    inv_smul_eq_iff.mpr (MulAction.mem_stabilizer_iff.mp s.2).symm
  have hmem : ∀ s : stabilizer Γ y0,
      (Quotient.mk'' ((((t * (s : Γ) : Γ) : Γ ⧸ H)).out⁻¹ • O0.out) : orbitRel.Quotient H Y) = b := by
    intro s
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (t * (s : Γ))
    rw [hh, ← ht, smul_smul]
    have e1 : (t * (s : Γ) * (h : Γ))⁻¹ * t = (h : Γ)⁻¹ * (s : Γ)⁻¹ := by group
    rw [e1, mul_smul, hinv s, ← hbq]
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨h⁻¹, rfl⟩))
  let Fib := {a : orbitRel.Quotient Γ Y × (Γ ⧸ H) //
    (Quotient.mk'' (a.2.out⁻¹ • a.1.out) : orbitRel.Quotient H Y) = b}
  let F : stabilizer Γ y0 → Fib := fun s => ⟨(O0, ((t * (s : Γ) : Γ) : Γ ⧸ H)), hmem s⟩
  have hF : ∀ s1 s2 : stabilizer Γ y0, F s1 = F s2 ↔ s1⁻¹ * s2 ∈ H.subgroupOf (stabilizer Γ y0) := by
    intro s1 s2
    rw [Subgroup.mem_subgroupOf]
    have e2 : (t * (s1 : Γ))⁻¹ * (t * (s2 : Γ)) = ((s1⁻¹ * s2 : stabilizer Γ y0) : Γ) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    constructor
    · intro h12
      have h3 : ((t * (s1 : Γ) : Γ) : Γ ⧸ H) = ((t * (s2 : Γ) : Γ) : Γ ⧸ H) :=
        congrArg (fun z : Fib => z.1.2) h12
      have h4 := QuotientGroup.eq.mp h3
      rw [e2] at h4
      exact h4
    · intro h12
      apply Subtype.ext
      refine Prod.ext rfl (QuotientGroup.eq.mpr ?_)
      show (t * (s1 : Γ))⁻¹ * (t * (s2 : Γ)) ∈ H
      rw [e2]
      exact h12
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨O, q⟩, hq⟩
    obtain ⟨h, hh⟩ : ∃ h : H, (h : Γ) • y0 = q.out⁻¹ • O.out := by
      have h1 : (orbitRel H Y) (q.out⁻¹ • O.out) y0 := Quotient.exact' (hq.trans hbq.symm)
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
      exact h1
    have hO : O = O0 := by
      rw [← Quotient.out_eq' O]
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
        ⟨q.out * h, by rw [mul_smul, hh, smul_inv_smul]⟩))
    subst hO
    refine ⟨⟨t⁻¹ * q.out * h, ?_⟩, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hh, smul_inv_smul, ← ht, inv_smul_smul]
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      show ((t * (t⁻¹ * q.out * (h : Γ)) : Γ) : Γ ⧸ H) = q
      rw [show t * (t⁻¹ * q.out * (h : Γ)) = q.out * (h : Γ) by group,
        QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.out_eq']
  rw [Subgroup.relIndex, Subgroup.index]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift F fun a b hab => (hF a b).mpr (QuotientGroup.leftRel_apply.mp hab)) ⟨?_, ?_⟩).symm
  · intro x y hxy
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr ((hF _ _).mp hxy))
  · intro z
    obtain ⟨s, rfl⟩ := hsurj z
    exact ⟨Quotient.mk'' s, rfl⟩
end UpperTheory.V.Z.Sym.Tf
