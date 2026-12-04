-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.int_of_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:42.629646+00:00
-- url     : https://prove2.me/submissions/dd3c51b8-0651-4abf-903d-80137a636158

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_23.hex_10.Thm_Formalism_L2_G_RelativeIndexFlags_single_intO
import Theorems.hex_21.hex_d9.Thm_P2M_Formalism_L2_G_RelativeIndexFlags_fst_mulVec__2a8591e62d69
import Theorems.hex_0e.hex_d1.Thm_Formalism_L2_G_RelativeIndexFlags_fst_latB
import Theorems.hex_ba.hex_a2.Thm_Formalism_L2_G_RelativeIndexFlags_entry_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
include halg
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {Lb : Submodule (𝓞 E) (Fin n → E)} (B B' : GL (Fin n) E)
    (hb : ∀ t : Fin n → v.adicCompletion F, (∃ x ∈ Formalism.L2.Herm.locL v Lb, ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, (((bc (piE v φ) B)⁻¹ : GL (Fin n) (v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion F)).mulVec t a ∈ v.adicCompletionIntegers F)
    (u : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hu : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) (latB B') ↔
      ((u⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x ∈
        latS (F := F) (v.adicCompletion F) (intV E v) Lb) :
    (∀ a b, (((bc (piE v φ) B')⁻¹ * bc (piF v φ) u * bc (piE v φ) B : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) a b ∈ v.adicCompletionIntegers F) ∧
    (∀ a b, (((bc (piE v φ) B)⁻¹ * (bc (piF v φ) u)⁻¹ * bc (piE v φ) B' : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) a b ∈ v.adicCompletionIntegers F) := by
  constructor
  · intro a b
    obtain ⟨x, hx, hxt⟩ := (hb (((bc (piE v φ) B : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ Pi.single b 1)).2 (fun a => by
        show ((((bc (piE v φ) B)⁻¹ : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ
          (((bc (piE v φ) B : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ
            Pi.single b 1)) a ∈ _
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        exact single_intO v b a)
    have hx' : (u : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x ∈
        latS (F := F) (v.adicCompletion F) (intV E v) (latB B') := by
      refine (hu _).2 ?_
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      exact hx
    have h3 := (fst_latB v φ halg B' _).1 ⟨_, hx', fun a => rfl⟩ a
    rw [fst_mulVec', (funext hxt : (fun a => (φ (x a)).1) = _)] at h3
    rw [entry_eq (((bc (piE v φ) B')⁻¹ * bc (piF v φ) u * bc (piE v φ) B : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) a b, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h3
  · intro a b
    obtain ⟨x, hx, hxt⟩ := (fst_latB v φ halg B' (((bc (piE v φ) B' : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ Pi.single b 1)).2 (fun a => by
        show ((((bc (piE v φ) B')⁻¹ : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ
          (((bc (piE v φ) B' : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ
            Pi.single b 1)) a ∈ _
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        exact single_intO v b a)
    have hx' := (hu x).1 hx
    have h3 := (hb _).1 ⟨_, hx', fun a => rfl⟩ a
    rw [fst_mulVec', (funext hxt : (fun a => (φ (x a)).1) = _), map_inv] at h3
    rw [entry_eq (((bc (piE v φ) B)⁻¹ * (bc (piF v φ) u)⁻¹ * bc (piE v φ) B' : GL (Fin n) (v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (v.adicCompletion F)) a b, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h3
end Formalism.L2.G.RelativeIndexFlags
