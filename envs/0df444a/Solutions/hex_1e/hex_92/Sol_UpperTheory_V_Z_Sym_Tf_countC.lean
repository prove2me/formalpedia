-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.countC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:14:59.191142+00:00
-- url     : https://prove2.me/submissions/2d58453a-444b-428b-b32a-e998b8f0c078

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks
import Theorems.hex_78.hex_df.Thm_UpperTheory_V_Z_Sym_Tf_sum_fib
import Theorems.hex_78.hex_78.Thm_UpperTheory_V_Z_Sym_Tf_rel_smul
import Theorems.hex_22.hex_9c.Thm_UpperTheory_V_Z_Sym_Tf_card_fib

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
theorem _root_.solution (Γ₀ H : Subgroup Γ) [Γ₀.Normal] (h0 : ∀ z ∈ Γ₀, ∀ y : Y, z • y = y) (hH : Γ₀ ≤ H)
    (hs : ∀ y : Y, Γ₀.relIndex (stabilizer Γ y) ≠ 0) (k : Y → V) (hk : ∀ h ∈ H, ∀ y, k (h • y) = k y)
    (fin : {b : orbitRel.Quotient H Y | k b.out ≠ 0}.Finite) :
    (Function.support fun a : orbitRel.Quotient Γ Y × (Γ ⧸ H) =>
      (Γ₀.relIndex (stabilizer Γ a.1.out) : ℂ)⁻¹ • k (a.2.out⁻¹ • a.1.out)).Finite ∧
    ∑ᶠ a : orbitRel.Quotient Γ Y × (Γ ⧸ H), (Γ₀.relIndex (stabilizer Γ a.1.out) : ℂ)⁻¹ • k (a.2.out⁻¹ • a.1.out) =
      ∑ᶠ b : orbitRel.Quotient H Y, (Γ₀.relIndex (H ⊓ stabilizer Γ b.out) : ℂ)⁻¹ • k b.out := by
  have hmul : ∀ y : Y, Γ₀.relIndex (H ⊓ stabilizer Γ y) * H.relIndex (stabilizer Γ y) =
      Γ₀.relIndex (stabilizer Γ y) := by
    intro y
    rw [Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.mpr hH]
  have hcne : ∀ y : Y, H.relIndex (stabilizer Γ y) ≠ 0 := fun y h => hs y (by rw [← hmul y, h, mul_zero])
  let m : orbitRel.Quotient Γ Y × (Γ ⧸ H) → orbitRel.Quotient H Y :=
    fun a => Quotient.mk'' (a.2.out⁻¹ • a.1.out)
  have key : ∀ a : orbitRel.Quotient Γ Y × (Γ ⧸ H),
      (Γ₀.relIndex (stabilizer Γ a.1.out) : ℂ)⁻¹ • k (a.2.out⁻¹ • a.1.out) =
      ((H.relIndex (stabilizer Γ (m a).out) : ℕ) : ℂ)⁻¹ •
        ((Γ₀.relIndex (H ⊓ stabilizer Γ (m a).out) : ℂ)⁻¹ • k (m a).out) := by
    intro a
    obtain ⟨h, hh⟩ : ∃ h : H, (h : Γ) • (a.2.out⁻¹ • a.1.out) = (m a).out := by
      have h1 : (orbitRel H Y) (m a).out (a.2.out⁻¹ • a.1.out) := Quotient.exact' (Quotient.out_eq' (m a))
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
      exact h1
    have hk' : k (m a).out = k (a.2.out⁻¹ • a.1.out) := by
      rw [← hh]
      exact hk h h.2 _
    have hidx : Γ₀.relIndex (stabilizer Γ (m a).out) = Γ₀.relIndex (stabilizer Γ a.1.out) := by
      rw [← hh, rel_smul, rel_smul]
    rw [smul_smul, ← mul_inv, ← Nat.cast_mul, mul_comm, hmul, hidx, hk']
  have hF'fin : (Function.support fun b : orbitRel.Quotient H Y =>
      (Γ₀.relIndex (H ⊓ stabilizer Γ b.out) : ℂ)⁻¹ • k b.out).Finite := by
    refine fin.subset ?_
    intro b hb hkb
    exact hb (by simp only [hkb, smul_zero])
  exact sum_fib m
    (fun a => (Γ₀.relIndex (stabilizer Γ a.1.out) : ℂ)⁻¹ • k (a.2.out⁻¹ • a.1.out))
    (fun b => (Γ₀.relIndex (H ⊓ stabilizer Γ b.out) : ℂ)⁻¹ • k b.out)
    (fun b => H.relIndex (stabilizer Γ b.out)) hF'fin (fun b _ => ⟨hcne _, card_fib H b⟩) key
end UpperTheory.V.Z.Sym.Tf
