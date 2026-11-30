-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_oneside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:34:55.558243+00:00
-- url     : https://prove2.me/submissions/1e72ed7b-109d-40c2-8a55-b435a5e78cb8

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
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_f8.hex_21.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_radL
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_2d.hex_60.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_inf
import Theorems.hex_9d.hex_3b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_aniso_nd
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_aniso
import Theorems.hex_d2.hex_c9.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_zc_exists
import Theorems.hex_88.hex_f4.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_kappa_ge
import Theorems.hex_34.hex_f0.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_arch
import Theorems.hex_f8.hex_ba.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_ker
import Theorems.hex_45.hex_9b.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_count
import Theorems.hex_a7.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_rank1
import Theorems.hex_ad.hex_47.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_radL_le
import Theorems.hex_c9.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_ln_le_Sp
import Theorems.hex_e7.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_al_Th
import Theorems.hex_73.hex_eb.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Psi_lat
import Theorems.hex_60.hex_53.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_ln_ne
import Theorems.hex_cb.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_count_pos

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
theorem _root_.solution (hc : StarConj E) (hΛ : Submodule.IsLattice E Λ) (hT : 0 < T) (hT' : 0 < T') (hg : 0 < g)
    (hz : IsLift Λ F) (hz' : IsLift Λ F') (hz'' : IsLift Λ F'') (hG' : Gval F F' ≠ 0)
    (hG'' : Gval F F'' ≠ 0) (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) (hPos'' : PosX F'')
    (hrk : finrank E (radL Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1) :
    ∃ Nr : ℕ, 0 < Nr ∧ iIdx Λ g F F'' * Nr ≤ Nat.card (gB Λ g F F'') ∧
      Real.sqrt (∏ _τ : E →+* ℂ, (T : ℝ)) / ((Nr : ℝ) * ∏ τ : E →+* ℂ, onePlusChSh T T' F F'' τ) ≤
        latDet S (rankOnePart Λ g F F' F'' β) := by
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have an' := h_Hp_aniso hU' (a_HNd F F' hG') hPos
  obtain ⟨f, hf⟩ := k_zc_exists (a_HInd F F'' hG'')
  obtain ⟨f1, s1⟩ := k_Psi_lat (F'' := F'') (β := β) hΛ hg hz hz' hG' hPos
  have hL : ∀ s ∈ rankOnePart Λ g F F' F'' β,
      ∃ x ∈ La Λ g F F', x ∈ radL Λ F F' F'' β ∧ k_al f β s = k_al f β x := by
    intro s hs
    obtain ⟨x, hx, θ, hθ, e⟩ := Submodule.mem_sup.1 hs.1.1
    have hθr : θ ∈ radL Λ F F' F'' β := c_Th_le_radL hU'' hθ
    refine ⟨x, hx, ?_, ?_⟩
    · have : x = s - θ := by rw [← e]; abel
      rw [this]
      exact sub_mem hs.2.1 hθr
    · rw [← e, map_add, k_al_Th hf hθ, add_zero]
  refine ⟨g_idx (rankOnePart Λ g F F' F'' β) (integralPartOfModule f β (rankOnePart Λ g F F' F'' β)),
    k_count_pos hΛ hg hP hz hz'' hG'' hf _ hL, k_count hΛ hg hP hz hz'' hG'' hf _ hL, ?_⟩
  · refine k_rank1 hc (k_al f β) (l := k_ln Λ F F' F'' β)
      (h_aniso_nd an' (k_ln_le_Sp.trans inf_le_left)) ?_ (k_ln_ne hΛ hz hz' hz'' hG' hPos hrk)
      (g_fg_le f1 inf_le_left) (h_span_inf (by rw [s1]; exact k_ln_le_Sp))
      (fun τ => onePlusChSh T T' F F'' τ)
      (fun τ => lt_of_lt_of_le zero_lt_one (k_kappa_ge hc hT hT' F F'' hz.2 hz''.2 hG'' hPos τ))
      (T : ℝ) (by exact_mod_cast hT) ?_
    · intro x hx h0
      have hxT := k_ker hc hΛ hT' hz.2 hz'.2 hz''.2 hG'' hP hPos hPos'' hf hx.1 h0
      exact an' x (k_radL_le hx.1) (c_mem_orth.1 hx.2 x hxT)
    · intro x hx τ
      exact k_arch hc hΛ hT hT' hz.2 hz'.2 hz''.2 hG'' hP hPos hPos'' hf hx.1 τ
end Formalism.MainNotions.LatticeGluingRadicals
