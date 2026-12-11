-- Prove2me | Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
-- name    : StableMatchingBounds_BasicSavings_Image
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:06:41.578696+00:00
-- url     : https://prove2.me/theorems/9105c35a-8e71-5e91-bfbc-3e2bd1d91236
-- title:
--   The image class of two-swap configurations
-- statement:
--   Defines imageOfC and its image classI, using the distinguished partner of the second swap in a class C configuration. Supplies the injectivity and inverse-image facts, disjointness from simplicity, and first and second support facts for the image. These identify the class cardinalities and support the credit estimates.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Image.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Image.lean#L9-L16, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Image.lean#L18-L31, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Image.lean#L34-L38, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Image.lean#L41-L43
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 一回の実行が swap なら、回転の参加者はその2人である。 -/
private theorem containsMan_iff_of_swap
    {dir : OutwardDirection} {M N : smp.StableMatching} {ρ : Rotation smp}
    (h : IsOutwardSequence dir M [ρ] N) {a b : smp.Man}
    (hab : a ≠ b) (hSwap : partnerPermutation M N = Equiv.swap a b) (x : smp.Man) :
    ρ.ContainsMan x ↔ x = a ∨ x = b := by
  rw [h.containsMan_iff_partnerPermutation_ne x, hSwap, Equiv.swap_apply_ne_self_iff]
  simp [hab]

/-- クラス C の男性の第2回転には、本人以外の参加者が一意に存在する。 -/
private theorem existsUnique_secondSwapPartner_of_mem_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : classC D dir) :
    ∃! a : smp.Man, a ≠ m.val ∧
      ∃ σ : OutwardRotation.ManChain D dir m.val,
        OutwardRotation.kthForMan D dir m.val 2 = some σ ∧ σ.val.toRotation.ContainsMan a := by
  obtain ⟨_, σ, a, _, _, _, hσ, _, _, hma, _, _, _, hStep₂, _, hSwap₂⟩ :=
    exists_two_swaps_of_mem_classC D dir m.val m.property
  have hParts := containsMan_iff_of_swap hStep₂ hma hSwap₂
  refine ⟨a, ⟨hma.symm, σ, hσ, (hParts a).mpr (Or.inr rfl)⟩, ?_⟩
  rintro x ⟨hx, σ', hσ', hMem⟩
  have hEq : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
  rw [hEq] at hMem
  exact ((hParts x).mp hMem).resolve_left hx

/-- クラス C の男性の image は、第2回転で相手を交換するもう一人の男性である。 -/
noncomputable def imageOfC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : classC D dir) : smp.Man :=
  Classical.choose (existsUnique_secondSwapPartner_of_mem_classC D dir m).exists

/-- クラス C の男性の image 全体。 -/
def classI (D : LowerSet (Rotation smp)) (dir : OutwardDirection) : Set smp.Man :=
  Set.range (imageOfC D dir)

/-- 選んだ image は、本人と異なる第2回転の参加者である。 -/
theorem imageOfC_spec
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : classC D dir) :
    imageOfC D dir m ≠ m.val ∧
      ∃ σ : OutwardRotation.ManChain D dir m.val,
        OutwardRotation.kthForMan D dir m.val 2 = some σ ∧
        σ.val.toRotation.ContainsMan (imageOfC D dir m) :=
  Classical.choose_spec (existsUnique_secondSwapPartner_of_mem_classC D dir m).exists

/-- m-chain の任意の回転以下に、その男性の第1回転がある。 -/
private theorem exists_first_rotation_le
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (σ : OutwardRotation.ManChain D dir m) :
    ∃ η : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m 1 = some η ∧ η ≤ σ := by
  classical
  let chain := OutwardRotation.manChainList D dir m
  have hMem : σ ∈ chain := by
    letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
    simp [chain, OutwardRotation.manChainList]
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hMem
  have hZero : 0 < chain.length := Nat.zero_lt_of_lt i.isLt
  let j : Fin chain.length := ⟨0, hZero⟩
  refine ⟨chain.get j, ?_, ?_⟩
  · change chain[0]? = some (chain.get j)
    exact List.getElem?_eq_some_iff.mpr ⟨hZero, rfl⟩
  · rw [← hi]
    by_cases h : i.val = 0
    · have hij : i = j := Fin.ext h
      rw [hij]
    · exact ((OutwardRotation.manChainList_sorted_lt D dir m).rel_get_of_lt
        (a := j) (b := i) (Nat.pos_of_ne_zero h)).le

/-- 男性の第2回転は image の第1回転であり、2人だけが参加する。 -/
private theorem first_rotation_imageOfC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : classC D dir) :
    ∃ (σ : OutwardRotation.ManChain D dir m.val)
      (η : OutwardRotation.ManChain D dir (imageOfC D dir m)),
      OutwardRotation.kthForMan D dir m.val 2 = some σ ∧
        OutwardRotation.kthForMan D dir (imageOfC D dir m) 1 = some η ∧
        η.val = σ.val ∧
        (∀ x, σ.val.toRotation.ContainsMan x ↔ x = m.val ∨ x = imageOfC D dir m) ∧
        (Cone.principal σ.val : Set (OutwardRotation D dir)).ncard = 2 := by
  obtain ⟨τ, σ, a, b, _, _, hσ, hlt, hCone, hma, hmb, hab, hStep₁, hStep₂, hSwap₁, hSwap₂⟩ :=
    exists_two_swaps_of_mem_classC D dir m.val m.property
  have hImage : imageOfC D dir m = a :=
    (existsUnique_secondSwapPartner_of_mem_classC D dir m).unique (imageOfC_spec D dir m)
      ⟨hma.symm, σ, hσ, (containsMan_iff_of_swap hStep₂ hma hSwap₂ a).mpr (Or.inr rfl)⟩
  subst a
  have hParts := containsMan_iff_of_swap hStep₂ hma hSwap₂
  let σImage : OutwardRotation.ManChain D dir (imageOfC D dir m) :=
    ⟨σ.val, (hParts _).mpr (Or.inr rfl)⟩
  obtain ⟨η, hη, hηLe⟩ := exists_first_rotation_le D dir (imageOfC D dir m) σImage
  have hηMem : η.val ∈ (Cone.principal σ.val : Set (OutwardRotation D dir)) := hηLe
  rw [hCone] at hηMem
  have hEq : η.val = σ.val := by
    rcases (show η.val = τ.val ∨ η.val = σ.val by simpa using hηMem) with h | h
    · have hOther := η.property
      change η.val.toRotation.ContainsMan (imageOfC D dir m) at hOther
      rw [h] at hOther
      exact (((containsMan_iff_of_swap hStep₁ hmb hSwap₁ _).mp hOther).elim
        (fun heq => hma heq.symm) hab).elim
    · exact h
  refine ⟨σ, η, hσ, hη, hEq, hParts, ?_⟩
  rw [hCone, Set.ncard_pair (show τ.val < σ.val from hlt).ne]

/-- Image の第1主コーンは、元の男性の第2主コーンである。 -/
theorem kthPrincipal_imageOfC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : classC D dir) :
    Cone.kthPrincipal D dir (imageOfC D dir m) 1 =
      Cone.kthPrincipal D dir m.val 2 := by
  obtain ⟨σ, η, hσ, hη, hEq, _, _⟩ := first_rotation_imageOfC D dir m
  simp [Cone.kthPrincipal, hσ, hη, hEq]

/-- 同じ image を持つクラス C の男性は一致する。 -/
theorem imageOfC_injective
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Function.Injective (imageOfC D dir) := by
  intro m m' hImage
  obtain ⟨σ, η, _, hη, hEq, hParts, _⟩ := first_rotation_imageOfC D dir m
  obtain ⟨σ', η', _, hη', hEq', _, _⟩ := first_rotation_imageOfC D dir m'
  let first (x : smp.Man) := (OutwardRotation.kthForMan D dir x 1).map Subtype.val
  have hFirst : first (imageOfC D dir m) = some η.val := by simp [first, hη]
  have hFirst' : first (imageOfC D dir m') = some η'.val := by simp [first, hη']
  have hLabel : η.val = η'.val :=
    Option.some.inj (hFirst.symm.trans ((congrArg first hImage).trans hFirst'))
  have hσ : σ.val = σ'.val := hEq.symm.trans (hLabel.trans hEq')
  have hContains := σ'.property
  change σ'.val.toRotation.ContainsMan m'.val at hContains
  rw [← hσ] at hContains
  apply Subtype.ext
  apply Eq.symm
  apply ((hParts m'.val).mp hContains).resolve_right
  intro h
  exact (imageOfC_spec D dir m').1 (hImage.symm.trans h.symm)

/-- Image のクラス C における一意な逆像。 -/
noncomputable def preimageOfI
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (a : classI D dir) : classC D dir :=
  (Equiv.ofInjective (imageOfC D dir) (imageOfC_injective D dir)).symm a

/-- 逆像を写すと元の image に戻る。 -/
theorem imageOfC_preimageOfI
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (a : classI D dir) :
    imageOfC D dir (preimageOfI D dir a) = a.val :=
  congrArg Subtype.val ((Equiv.ofInjective (imageOfC D dir)
    (imageOfC_injective D dir)).apply_symm_apply a)

/-- Image の第1 support は3人で、第2 support の大きさは4以上である。 -/
theorem kthSupportSize_imageOfC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : classC D dir) :
    Cone.kthSupportSize D dir (imageOfC D dir m) 1 = 3 ∧
      4 ≤ Cone.kthSupportSize D dir (imageOfC D dir m) 2 := by
  constructor
  · have hEq : Cone.kthSupportSize D dir (imageOfC D dir m) 1 =
        Cone.kthSupportSize D dir m.val 2 := by
      simp only [Cone.kthSupportSize, Cone.kthSupport, Nat.zero_add, Nat.reduceAdd,
        kthPrincipal_imageOfC]
    exact hEq.trans m.property.2
  · obtain ⟨σ, η, _, hη, hEq, _, hCard⟩ := first_rotation_imageOfC D dir m
    cases hζ : OutwardRotation.kthForMan D dir (imageOfC D dir m) 2 with
    | none => simp [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hζ]
    | some ζ =>
        have hlt : η < ζ := OutwardRotation.kthForMan_lt_of_lt D dir (imageOfC D dir m)
          (by decide) hη hζ
        have hltVal : σ.val < ζ.val := by
          rw [← hEq]
          exact hlt
        let K := Cone.principal σ.val
        let L := Cone.principal ζ.val
        have hStrict : (K : Set (OutwardRotation D dir)) ⊂ (L : Set (OutwardRotation D dir)) := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨fun ρ hρ => le_trans hρ hltVal.le, ?_⟩
          intro h
          have hSelf : ζ.val ∈ (L : Set (OutwardRotation D dir)) := le_rfl
          rw [← h] at hSelf
          exact (not_le_of_gt hltVal) hSelf
        have hMore := Set.ncard_lt_ncard hStrict
        change (K : Set (OutwardRotation D dir)).ncard = 2 at hCard
        rw [hCard] at hMore
        have hSizeLower : (3 : ℕ∞) ≤ L.support.encard := by
          simpa [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hζ, L] using
            (Cone.succ_le_kthSupportSize D dir (imageOfC D dir m) 2)
        have hSize : (4 : ℕ∞) ≤ L.support.encard := by
          by_contra! hSmall
          have hCast := (Set.toFinite L.support).cast_ncard_eq
          rw [← hCast] at hSizeLower hSmall
          have hLower : 3 ≤ L.support.ncard := by exact_mod_cast hSizeLower
          have hUpper : L.support.ncard < 4 := by exact_mod_cast hSmall
          have hTooFew := L.ncard_le_two_of_support_ncard_eq_three (by omega)
          omega
        simpa [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hζ, L] using hSize

/-- クラス I と simple な男性の集合は互いに素である。 -/
theorem disjoint_classI_simple
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Disjoint (classI D dir) {m | IsSimple D dir m} := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨m, rfl⟩ hSimple
  change Cone.kthSupportSize D dir (imageOfC D dir m) 1 = 2 at hSimple
  rw [(kthSupportSize_imageOfC D dir m).1] at hSimple
  norm_num at hSimple

end StableMatchingBounds


