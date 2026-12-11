-- Prove2me | Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
-- name    : StableMatchingBounds_ConeCandidates_SupportSize
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:05:40.770368+00:00
-- url     : https://prove2.me/theorems/bd75f39e-816c-5b75-9fe0-80e3e28910fb
-- title:
--   Lower bound on the size of a man's depth support
-- statement:
--   Provides the embedded Lemma 3.8, Cone.succ_le_kthSupportSize. For every downset $D$, direction $e$, man $m$ and natural depth $k$ it proves $k+1\le T_k$ in the extended naturals, where $T_k$ is Cone.kthSupportSize. At depth zero the support is the singleton of $m$. An absent support has extended size $\infty$. **Formalization Note.** The paper states the result at positive depths. The Lean declaration also treats depth zero. This is the support bound needed for geometric domination of the unrevealed-depth tails.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/ConeCandidates/SupportSize.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/ConeCandidates/SupportSize.lean#L9-L138
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 3.8 (corresponding result or component), PDF page 18, https://arxiv.org/pdf/2611.06604v1#page=18

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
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

/-- 第 `k` support のサイズは少なくとも `k + 1` である。 -/
theorem Cone.succ_le_kthSupportSize
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) :
    ((k + 1 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k := by
  classical
  have partnerNeOfRotation (A B : Cone D dir) (hAB : A ≤ B) {ρ : OutwardRotation D dir}
      (hA : ρ ∉ A) (hB : ρ ∈ B) (hm : ρ.toRotation.ContainsMan m) :
      (StableMatching.ofRotationLowerSet A.targetLowerSet).matching.partnerOfMan m ≠
        (StableMatching.ofRotationLowerSet B.targetLowerSet).matching.partnerOfMan m := by
    have hInj : Function.Injective (OutwardRotation.toRotation (D := D) (dir := dir)) := by
      cases dir <;> intro σ τ hEq <;> exact Subtype.ext hEq
    have hImage : A.toRotationSet ⊆ B.toRotationSet := Set.image_mono hAB
    have hNotImage : ρ.toRotation ∉ A.toRotationSet := by
      rintro ⟨τ, hτ, hEq⟩
      exact hA (hInj hEq ▸ hτ)
    have hMemImage : ρ.toRotation ∈ B.toRotationSet := ⟨ρ, hB, rfl⟩
    have neOfWitness (E F : LowerSet (Rotation smp)) (hEF : E ≤ F)
        (hE : ρ.toRotation ∉ E) (hF : ρ.toRotation ∈ F) :
        (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m ≠
          (StableMatching.ofRotationLowerSet F).matching.partnerOfMan m := by
      obtain ⟨rs, hMem, hOrder⟩ := Rotation.exists_linearExtension E F
      have hSeq := Rotation.isEliminationSequence_of_linearExtension E F rs hEF hMem hOrder
      exact (hSeq.partnerOfMan_ne_iff_exists_containsMan m).mpr
        ⟨ρ.toRotation, (hMem _).mpr ⟨hF, hE⟩, hm⟩
    cases dir with
    | forward =>
      apply neOfWitness A.targetLowerSet B.targetLowerSet
      · exact fun _ h => h.elim Or.inl (fun h => Or.inr (hImage h))
      · exact fun h => h.elim (show ForwardRotation D from ρ).property hNotImage
      · exact Or.inr hMemImage
    | backward =>
      apply Ne.symm
      apply neOfWitness B.targetLowerSet A.targetLowerSet
      · exact fun _ h => ⟨h.1, fun hρ => h.2 (hImage hρ)⟩
      · exact fun h => h.2 hMemImage
      · exact ⟨(OrderDual.ofDual (show BackwardRotation D from ρ)).property, hNotImage⟩
  cases k with
  | zero => simp [Cone.kthSupportSize, Cone.kthSupport]
  | succ k =>
    cases hK : Cone.kthPrincipal D dir m (k + 1) with
    | none => simp [Cone.kthSupportSize, Cone.kthSupport, hK]
    | some K =>
      obtain ⟨ρ, hρ, hGenerator⟩ := Option.map_eq_some_iff.mp hK
      let chain := OutwardRotation.manChainList D dir m
      change chain[k]? = some ρ at hρ
      obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hρ
      have hm : m ∈ K.support := by
        rw [← hGenerator]
        exact ⟨ρ.val, le_rfl, ρ.property⟩
      -- 深さ 0 では空のコーンを実行する。
      let coneAt (i : ℕ) : Cone D dir := (Cone.kthPrincipal D dir m i).getD ⊥
      have hConeAtLast : coneAt (k + 1) = K := by simp [coneAt, hK]
      have hConeAtSome {i : ℕ} (hi : i ≤ k + 1) (hiPos : 0 < i) :
          Cone.kthPrincipal D dir m i = some (coneAt i) := by
        cases i with
        | zero => exact (Nat.lt_irrefl 0 hiPos).elim
        | succ i =>
          have hi' : i < chain.length := (Nat.le_of_succ_le_succ hi).trans_lt hk
          let τ := chain[i]'hi'
          have hτ : OutwardRotation.kthForMan D dir m (i + 1) = some τ :=
            List.getElem?_eq_some_iff.mpr ⟨hi', rfl⟩
          simp [coneAt, Cone.kthPrincipal, hτ]
      have hConeAtLe {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) : coneAt i ≤ coneAt j := by
        cases i with
        | zero => exact bot_le
        | succ i =>
          have hi : 0 < i + 1 := Nat.zero_lt_succ i
          exact Cone.kthPrincipal_le_of_le D dir m hij (hConeAtSome (hij.trans hj) hi)
            (hConeAtSome hj (hi.trans_le hij))
      have hCount {i : ℕ} (hi : i ≤ k + 1) :
          ({τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt i} : Set _).ncard = i := by
        cases i with
        | zero =>
          have hEmpty : {τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt 0} = ∅ := by
            ext τ
            exact Iff.rfl
          rw [hEmpty, Set.ncard_empty]
        | succ i =>
          exact Cone.ncard_manChain_kthPrincipal D dir m (hConeAtSome hi (Nat.zero_lt_succ i))
      let initial := StableMatching.ofRotationLowerSet D
      let women := initial.matching.partnerOfMan '' K.support
      -- 各時点の相手を、第 k support の実行開始時の相手集合に入れる。
      have partnerMem (i : Fin (k + 1 + 1)) :
          (StableMatching.ofRotationLowerSet (coneAt i.val).targetLowerSet).matching.partnerOfMan m
            ∈ women := by
        let A := coneAt i.val
        have hAK : A ≤ K := hConeAtLast ▸ hConeAtLe (Nat.le_of_lt_succ i.isLt) le_rfl
        obtain ⟨rs, hMem, hOrder⟩ := A.exists_linearExtension
        have hSeq := A.isOutwardSequence_of_linearExtension rs hMem hOrder
        have hKeep := hSeq.image_partnerOfMan_eq K.support (by
          intro τ hτ v hv
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
          exact ⟨σ, hAK ((hMem σ).mp hσ), hv⟩)
        change _ ∈ initial.matching.partnerOfMan '' K.support
        rw [hKeep]
        exact ⟨m, hm, rfl⟩
      let partnerAt (i : Fin (k + 1 + 1)) : women :=
        ⟨(StableMatching.ofRotationLowerSet (coneAt i.val).targetLowerSet).matching.partnerOfMan m,
          partnerMem i⟩
      have hPartnerNe {i j : Fin (k + 1 + 1)} (hij : i < j) : partnerAt i ≠ partnerAt j := by
        have hi := Nat.le_of_lt_succ i.isLt
        have hj := Nat.le_of_lt_succ j.isLt
        have hNotSubset :
            ¬ ({τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt j.val} : Set _) ⊆
              {τ | τ.val ∈ coneAt i.val} := by
          intro hSubset
          have hLe := Set.ncard_le_ncard hSubset
          rw [hCount hj, hCount hi] at hLe
          exact (not_le_of_gt hij) hLe
        obtain ⟨τ, hτj, hτi⟩ := Set.not_subset.mp hNotSubset
        intro hEq
        exact partnerNeOfRotation (coneAt i.val) (coneAt j.val) (hConeAtLe hij.le hj)
          hτi hτj τ.property (congrArg Subtype.val hEq)
      have hInj : Function.Injective partnerAt := by
        intro i j hEq
        rcases lt_trichotomy i j with h | h | h
        · exact (hPartnerNe h hEq).elim
        · exact h
        · exact (hPartnerNe h hEq.symm).elim
      have hCard := Nat.card_le_card_of_injective partnerAt hInj
      rw [Nat.card_fin, Nat.card_coe_set_eq] at hCard
      have hWomen : women.ncard ≤ K.support.ncard := Set.ncard_image_le
      have hS : Cone.kthSupport D dir m (k + 1) = some K.support := by
        simp [Cone.kthSupport, hK]
      rw [Cone.kthSupportSize, hS]
      change _ ≤ K.support.encard
      rw [← (Set.toFinite K.support).cast_ncard_eq]
      exact_mod_cast hCard.trans hWomen

end StableMatchingBounds


