-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.finsum_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:11:50.19224+00:00
-- url     : https://prove2.me/submissions/bc93e6b4-8eb8-46a4-8fc6-623c9cc87adb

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
theorem _root_.solution (Γ₀ : Subgroup Γ) (h0 : ∀ z ∈ Γ₀, ∀ y : Y, z • y = y) (k : Y → V) (hk : (Function.support k).Finite) :
    {b : orbitRel.Quotient Γ₀ Y | k b.out ≠ 0}.Finite ∧
    ∑ᶠ b : orbitRel.Quotient Γ₀ Y, (Γ₀.relIndex (Γ₀ ⊓ stabilizer Γ b.out) : ℂ)⁻¹ • k b.out = ∑ᶠ y, k y := by
  have hrel : ∀ y y' : Y, (orbitRel Γ₀ Y) y y' → y = y' := by
    intro y y' h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
    obtain ⟨g, hg⟩ := h
    rw [← hg, Subgroup.smul_def]
    exact h0 g g.2 y'
  let e : Y ≃ orbitRel.Quotient Γ₀ Y :=
    { toFun := fun y => Quotient.mk'' y
      invFun := fun b => b.out
      left_inv := fun y => hrel _ _ (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' y : orbitRel.Quotient Γ₀ Y)))
      right_inv := fun b => Quotient.out_eq' b }
  refine ⟨?_, ?_⟩
  · refine (hk.image e).subset ?_
    intro b hb
    exact ⟨b.out, hb, Quotient.out_eq' b⟩
  · have hcoef : ∀ b : orbitRel.Quotient Γ₀ Y, Γ₀.relIndex (Γ₀ ⊓ stabilizer Γ b.out) = 1 :=
      fun b => Subgroup.relIndex_eq_one.mpr inf_le_left
    simp only [hcoef, Nat.cast_one, inv_one, one_smul]
    exact finsum_comp_equiv e.symm (f := k)
end UpperTheory.V.Z.Sym.Tf
