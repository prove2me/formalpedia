-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_b_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:23.948143+00:00
-- url     : https://prove2.me/submissions/60b583d1-ee97-4d5e-9a22-ef483871e5e6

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
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_orth_anti
import Theorems.hex_2f.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_Hp
import Theorems.hex_f8.hex_db.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX
import Theorems.hex_1c.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX__a4a59adea137
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_b0.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus__c4288ce1ecc7
import Theorems.hex_26.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX
import Theorems.hex_65.hex_07.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX__d345fb27d360
import Theorems.hex_3d.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_iso
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_beta_orthXplus
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th
import Theorems.hex_1d.hex_63.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th___d66cd3e39289
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_fa.hex_36.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_bForm_sub_left
import Theorems.hex_ee.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_bForm_sub_right
import Theorems.hex_72.hex_5f.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_left
import Theorems.hex_52.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_right
import Theorems.hex_3a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_hT_add_X
import Theorems.hex_6f.hex_95.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_CS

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
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) (hP : IsPair Λ F F' F'' β g)
    (hU' : HU Λ F F') (hU'' : HU Λ F F'')
    (hPos : PosX F) (hPos'' : PosX F'') (W : Submodule E S.V) (hW : W ≤ orth S (Xplus F)) :
    ∀ τ : E →+* ℂ, ∀ x' ∈ La Λ g F F', ∀ x'' ∈ La Λ g F F'', ∀ s' s'' : S.V,
      IsProjS Λ F F' F'' β W x' s' → IsProjS Λ F F' F'' β W x'' s'' →
        ‖τ (bForm β x' x'')‖ ≤
          2 * Real.sqrt (nrm S τ s') * Real.sqrt (nrm S τ s'') := by
  intro τ x' hx' x'' hx'' s' s'' p' p''
  obtain ⟨θ', hθ', ξ', hξ', e'⟩ := Submodule.mem_sup.1 p'.2
  obtain ⟨θ, hθ, ξ, hξ, e''⟩ := Submodule.mem_sup.1 p''.2
  obtain ⟨θ₂, hh, ha, hb⟩ := c_mem_Th.1 hθ
  have hθ₂ : θ₂ ∈ Th'' Λ F F' F'' β := c_mem_Th''.2 ⟨θ, hh, ha, hb⟩
  have hs' : s' ∈ orth S (Xsp F) := c_orth_anti (c_X_le_Xplus F) (hW p'.1.1)
  have hs'' : s'' ∈ orth S (Xsp F) := c_orth_anti (c_X_le_Xplus F) (hW p''.1.1)

  have hp : x' - θ' = s' + ξ' := by
    have hx : x' = θ' + ξ' + s' := by rw [e']; abel
    rw [hx]; abel
  have hq : x'' - θ₂ = s'' + ((θ - θ₂) + ξ) := by
    have hx : x'' = θ + ξ + s'' := by rw [e'']; abel
    rw [hx]; abel
  have hpH : x' - θ' ∈ Hp Λ F F' := (Hp Λ F F').sub_mem (c_La_Hp Λ g hx') (c_Th_le_Hp hθ')
  have hqH : x'' - θ₂ ∈ Hp Λ F F'' := (Hp Λ F F'').sub_mem (c_La_Hp Λ g hx'') hh.2
  have b1 : bForm β x' x'' = bForm β (x' - θ') (x'' - θ₂) := by
    rw [c_bForm_sub_right, c_bForm_sub_left,
      c_b_vanish_left hθ' (c_La_orthX Λ g hx'') (c_La_orthX' Λ g hx''),
      c_b_vanish_right hP hθ₂ (c_Hp_orthX Λ hU' hpH) (c_Hp_orthX' Λ hU' hpH)]
    ring
  have n1 : nrm S τ (x' - θ') = nrm S τ s' := by
    unfold nrm; rw [hp, c_hT_add_X F hs' hξ']
  have n2 : nrm S τ (x'' - θ₂) = nrm S τ s'' := by
    unfold nrm; rw [hq, c_hT_add_X F hs'' ((Xsp F).add_mem ha hξ)]
  have n3 : nrm S τ (β (x' - θ')) = nrm S τ s' := by
    rw [← n1]; unfold nrm; rw [c_iso hP]
  have c1 := c_CS hS hPos τ (c_Hp_orthXplus Λ hU' hpH) (c_Hp_orthXplus Λ hU'' hqH)
  have c2 := c_CS hS hPos'' τ (c_beta_orthXplus hP (c_Hp_orthXplus' Λ hU' hpH))
    (c_Hp_orthXplus' Λ hU'' hqH)
  rw [n1, n2] at c1
  rw [n3, n2] at c2
  rw [b1]
  unfold bForm
  rw [map_sub]
  calc ‖τ (S.hT (x' - θ') (x'' - θ₂)) - τ (S.hT (β (x' - θ')) (x'' - θ₂))‖
      ≤ ‖τ (S.hT (x' - θ') (x'' - θ₂))‖ + ‖τ (S.hT (β (x' - θ')) (x'' - θ₂))‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt (nrm S τ s') * Real.sqrt (nrm S τ s'') := by linarith
end Formalism.MainNotions.LatticeGluingRadicals
