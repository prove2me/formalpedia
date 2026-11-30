-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:58:44.628962+00:00
-- url     : https://prove2.me/submissions/d89aba52-b677-4917-a44f-59ad5f944b8c

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_ba.hex_67.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_nonneg
import Theorems.hex_ac.hex_fc.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_unique_pair
import Theorems.hex_1e.hex_e7.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_scaling
import Theorems.hex_37.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_scaling_right
import Theorems.hex_2c.hex_02.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_al_apply
import Theorems.hex_fd.hex_bd.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_zc_sg
import Theorems.hex_e7.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_kappa_eq
import Theorems.hex_59.hex_a0.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_chSh_nonneg
import Theorems.hex_e7.hex_fd.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_invSh_nonneg
import Theorems.hex_70.hex_72.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_real
import Theorems.hex_bc.hex_b4.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_normal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) (hΛ : Submodule.IsLattice E Λ) (hT : 0 < T) (hT' : 0 < T')
    (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z) (hG'' : Gval F F'' ≠ 0)
    (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) (hPos'' : PosX F'') {f : S.V →ₗ[E] E}
    (hf : k_IsZc F F'' f) {x : S.V} (hx : x ∈ radL Λ F F' F'' β) (τ : E →+* ℂ) :
    (T : ℝ) * ‖τ (k_al f β x)‖ ^ 2 ≤ onePlusChSh T T' F F'' τ ^ 2 * nrm S τ x := by
  obtain ⟨th, hth, y, hy, y'', hy'', e1, e2, hn⟩ := k_normal hc hΛ hz hz' hz'' hG'' hP hPos hx
  obtain ⟨hn1, hn2⟩ := hn τ
  obtain ⟨p1, hp1, -⟩ := lemma_two_unique_pair Λ hΛ F F'' hz hz'' hG'' y hy 0 (zero_mem _)
  obtain ⟨p2, hp2, -⟩ := lemma_two_unique_pair Λ hΛ F F'' hz hz'' hG'' 0 (zero_mem _) y'' hy''
  have v1 := (lemma_two_norm_scaling hc hT hT' F F'' hz hz'' hG'' hPos τ hy.2 (zero_mem _) hp1).1
  have v2 := (lemma_two_norm_scaling_right hc hT hT' F F'' hz hz'' hG'' hPos'' τ (zero_mem _) hy''.2 hp2).1
  have a1 := k_zc_sg hf hz hz'' hp1
  have a2 := k_zc_sg hf hz hz'' hp2
  have ea : k_al f β x = p1.1 + p2.1 := by
    rw [k_al_apply, ← a1, ← a2, ← map_add]
    congr 1
    rw [e2]
    nth_rewrite 1 [e1]
    abel
  have hny : 0 ≤ nrm S τ y := p_nonneg hPos τ hy.2
  rw [← hn1] at v2
  have key := k_real (T : ℝ) ‖τ p1.1‖ ‖τ p2.1‖ (chSh T T' F F'' τ) (invSh T T' F F'' τ) (nrm S τ y)
    ‖τ (k_al f β x)‖ (Nat.cast_nonneg _) (norm_nonneg _) (norm_nonneg _) (k_chSh_nonneg F F'' τ)
    (k_invSh_nonneg F F'' τ) hny (norm_nonneg _) (by rw [ea, map_add]; exact norm_add_le _ _) v1 v2
  rw [k_kappa_eq]
  exact key.trans (mul_le_mul_of_nonneg_left hn2 (sq_nonneg _))
end Formalism.MainNotions.LatticeGluingRadicals
