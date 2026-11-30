-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.rename_mul_rename_mem_span_productBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:14.885185+00:00
-- url     : https://prove2.me/submissions/1017c1e4-16aa-4298-a186-7cbaabf0c6ea

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_59.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RenameMulRenameMemSpanProductBasis
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ)
    {b' b'' : Fin N → ℕ} (hb : ∀ i, b' i + b'' i = B i) {G1 : MvPolynomial (Fin N × Fin r) R}
    {G2 : MvPolynomial (Fin N × Fin K) R} (h1 : G1 ∈ Pol R r b') (h2 : G2 ∈ Pol R K b'') :
    rename (plVar (K := K)) G1 * rename (tanVar (r := r)) G2 ∈ Submodule.span R (Set.range (pvec R r K LL B)) := by
  rw [← (standardPath_basis_any_ring R N r LL b').2] at h1
  rw [← (standardPath_basis_any_ring R N K LL b'').2] at h2
  induction h1 using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨P1, I', hI', rfl⟩ := hy
    induction h2 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨P2, I'', hI'', rfl⟩ := hz
      exact Submodule.subset_span
        ⟨⟨((P1.mu, I'), (P2.mu, I'')), ⟨b', b'', hb, ⟨P1, rfl⟩, ⟨P2, rfl⟩⟩, hI', hI''⟩, rfl⟩
    | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => rw [map_zero, zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
end Formalism.MainNotions.G.ColumnFamilies
