-- Prove2me | solution 1 for GlobalTheory.OrdLoc.ordEqs_conjBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:08.848263+00:00
-- url     : https://prove2.me/submissions/0b9f79af-c723-4078-8e1c-e86c77843069

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicProperties
import Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
import Definitions.hex_30.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryIdealSaturatorsConjInvariant
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_OrdLoc_conjBy_mat
import Theorems.hex_3e.hex_fe.Thm_GlobalTheory_OrdLoc_ent_mem_mul
import Theorems.hex_42.hex_49.Thm_GlobalTheory_OrdLoc_conj_sub_scalar
import Theorems.hex_3d.hex_8d.Thm_GlobalTheory_OrdLoc_conj_mul_three_alt
import Theorems.hex_c8.hex_2c.Thm_GlobalTheory_OrdLoc_unconj
import Theorems.hex_5d.hex_7a.Thm_GlobalTheory_OrdLoc_trace_conj
import Theorems.hex_bf.hex_a4.Thm_GlobalTheory_OrdLoc_charpoly_conj
import Theorems.hex_27.hex_bd.Thm_GlobalTheory_OrdLoc_fr_isFr
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_OrdLoc_hl_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc
namespace GlobalTheory.OrdLoc
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O) {C : Type} [CommRing C] [Algebra O C] (r : GQ l →* GG 3 C) (h : GL (Fin 3) C), HasMult D.η r → GlobalTheory.OrdLoc.ordIdeal D (conjBy h r) = GlobalTheory.OrdLoc.ordIdeal D r ∧ (∀ a, GlobalTheory.OrdLoc.dd D (conjBy h r) a = GlobalTheory.OrdLoc.dd D r a) ∧ GlobalTheory.OrdLoc.del D (conjBy h r) = GlobalTheory.OrdLoc.del D r := by
  intro l _ O _ _ _ D C _ _ r h hr
  have hR : ∀ s ∈ D.HL, (r s).right = 1 := fun s hs =>
    (hr s).trans (MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hs).1)
  have hM : ∀ s ∈ D.HL, (conjBy h r s).mat = (h : Matrix (Fin 3) (Fin 3) C) * (r s).mat *
      ((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) := fun s hs => conjBy_mat h r s (hR s hs)
  have hsh : ∀ s ∈ D.HL, ∀ a, sh D (conjBy h r) a s = (h : Matrix (Fin 3) (Fin 3) C) * sh D r a s *
      ((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) := by
    intro s hs a
    unfold sh
    rw [hM s hs, conj_sub_scalar]
  have hs0 : s0 D ∈ D.HL := (GlobalTheory.OrdLoc.hl_basic D).2.2.2.2.1
  obtain ⟨⟨hfr, -⟩, -⟩ := GlobalTheory.OrdLoc.fr_isFr D
  have htr : ∀ a, tr D (conjBy h r) a = tr D r a := by
    intro a
    unfold tr
    rw [hsh _ hs0, hsh _ hs0, hM _ hfr, conj_mul_three_alt, trace_conj]
  have hdd : ∀ a, dd D (conjBy h r) a = dd D r a := by
    intro a
    unfold dd
    rw [htr, htr]
  refine ⟨?_, hdd, ?_⟩
  · unfold ordIdeal
    apply le_antisymm
    · refine Ideal.span_le.2 (Set.union_subset ?_ ?_)
      · rintro x ⟨s, hs, i, rfl⟩
        apply Ideal.subset_span
        refine Or.inl ⟨s, hs, i, ?_⟩
        rw [hM s (Subgroup.mem_inf.1 hs).1, charpoly_conj]
      · rintro x ⟨s, hs, i, j, rfl⟩
        rw [hsh _ (Subgroup.mem_inf.1 (hs 0)).1, hsh _ (Subgroup.mem_inf.1 (hs 1)).1,
          hsh _ (Subgroup.mem_inf.1 (hs 2)).1, conj_mul_three_alt]
        apply ent_mem_mul
        intro i' j'
        exact Ideal.subset_span (Or.inr ⟨s, hs, i', j', rfl⟩)
    · refine Ideal.span_le.2 (Set.union_subset ?_ ?_)
      · rintro x ⟨s, hs, i, rfl⟩
        apply Ideal.subset_span
        refine Or.inl ⟨s, hs, i, ?_⟩
        rw [hM s (Subgroup.mem_inf.1 hs).1, charpoly_conj]
      · rintro x ⟨s, hs, i, j, rfl⟩
        rw [unconj h (sh D r 0 (s 0) * sh D r 1 (s 1) * sh D r 2 (s 2))]
        apply ent_mem_mul
        intro i' j'
        apply Ideal.subset_span
        refine Or.inr ⟨s, hs, i', j', ?_⟩
        rw [hsh _ (Subgroup.mem_inf.1 (hs 0)).1, hsh _ (Subgroup.mem_inf.1 (hs 1)).1,
          hsh _ (Subgroup.mem_inf.1 (hs 2)).1, conj_mul_three_alt]
  · unfold del
    rw [hdd 0, hdd 1]
end GlobalTheory.OrdLoc
