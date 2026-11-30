-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_normals_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:32.644141+00:00
-- url     : https://prove2.me/submissions/a0691f7d-b5ad-4115-8e77-60c975b02ff5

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
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_f9.hex_a1.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_symm_zero
import Theorems.hex_7d.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_orth_orth
import Theorems.hex_ca.hex_14.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_beta_orth
import Theorems.hex_49.hex_08.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_Th___cases_8e780d7cba91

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hp : IsPair Λ F F' F'' β g) (hc : IsCompl (UUE Λ F F'') (Hp Λ F F''))
    (hA3 : Hp Λ F F'' = Th'' Λ F F' F'' β) :
    (∀ y ∈ Ylift Λ F F', y ∈ Ylift Λ F F'') ∧ (∀ y' ∈ Ylift' Λ F F', β y' ∈ Ylift' Λ F F'') := by
  have hoo : orth S (Hp Λ F F'') = UUE Λ F F'' := d_orth_orth _ hc
  constructor
  · intro y hy
    refine ⟨?_, hy.2⟩
    change y ∈ UUE Λ F F''
    rw [← hoo, a_mem_orth]
    intro x₂ hx₂
    rw [hA3] at hx₂
    obtain ⟨x₁, hx₁, h1, -⟩ := d_Th''_cases hx₂
    have e1 : S.hT x₁ y = 0 := d_symm_zero ((a_mem_orth _ _).1 hx₁ y hy.1)
    have e2 : S.hT (x₁ - x₂) y = 0 :=
      (a_mem_orth _ _).1 hy.2 _ (Submodule.mem_sup_left h1)
    rw [map_sub, LinearMap.sub_apply, e1, zero_sub, neg_eq_zero] at e2
    exact e2
  · intro y' hy'
    have hb := d_beta_orth hp hy'.2
    refine ⟨?_, hb⟩
    change β y' ∈ UUE Λ F F''
    rw [← hoo, a_mem_orth]
    intro x₂ hx₂
    rw [hA3] at hx₂
    obtain ⟨x₁, hx₁, -, h2⟩ := d_Th''_cases hx₂
    have e1 : S.hT (β x₁) (β y') = 0 := by
      rw [hp.1.1 x₁ y']
      exact d_symm_zero ((a_mem_orth _ _).1 hx₁ y' hy'.1)
    have e2 : S.hT (β x₁ - x₂) (β y') = 0 :=
      (a_mem_orth _ _).1 hb _ (Submodule.mem_sup_left h2)
    rw [map_sub, LinearMap.sub_apply, e1, zero_sub, neg_eq_zero] at e2
    exact e2
end Formalism.MainNotions.LatticeGluingRadicals
