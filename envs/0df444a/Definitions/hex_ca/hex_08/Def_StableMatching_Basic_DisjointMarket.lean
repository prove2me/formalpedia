-- Prove2me | Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
-- name    : StableMatching_Basic_DisjointMarket
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:49:01.578532+00:00
-- url     : https://prove2.me/theorems/ca082034-f015-5d14-8870-a4b7ca53af55
-- title:
--   Combining disjoint stable marriage markets
-- statement:
--   Defines the disjoint market from sum types of the original labels. Its preferences rank agents from their own market before cross-market alternatives while preserving within-market ranks. combinedRanks and matchingEquiv implement the construction, and combineStable maps a pair of component stable matchings to a stable matching of the combined market.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L8-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L12-L14, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L16-L19, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L21-L24
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

variable {k l : ℕ}

/-- 市場の男性と内部番号の間の全単射。 -/
private def manLabels (I : SMP k) : I.Man ≃ Fin k :=
  ⟨SMP.Man.val, SMP.Man.mk, fun _ => rfl, fun _ => rfl⟩

/-- 市場の女性と内部番号の間の全単射。 -/
private def womanLabels (I : SMP k) : I.Woman ≃ Fin k :=
  ⟨SMP.Woman.val, SMP.Woman.mk, fun _ => rfl, fun _ => rfl⟩

/-- 男性から見た女性の順位を全単射として取り出す。 -/
private noncomputable def manRanks (I : SMP k) (m : I.Man) : I.Woman ≃ Fin k :=
  Equiv.ofBijective (manRank m) ⟨manRank_injective m,
    fun r => ⟨womanAtRank m r, manRank_womanAtRank m r⟩⟩

/-- 女性から見た男性の順位を全単射として取り出す。 -/
private noncomputable def womanRanks (I : SMP k) (w : I.Woman) : I.Man ≃ Fin k :=
  Equiv.ofBijective (womanRank w) ⟨womanRank_injective w,
    fun r => ⟨manAtRank w r, womanRank_manAtRank w r⟩⟩

/-- 左側の候補を先に並べた順位表を作る。 -/
private def preferFirst {A B : Type*} (e : A ≃ Fin k) (f : B ≃ Fin l) :
    A ⊕ B ≃ Fin (k + l) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv

/-- 右側の候補を先に並べた順位表を作る。 -/
private def preferSecond {A B : Type*} (e : A ≃ Fin k) (f : B ≃ Fin l) :
    A ⊕ B ≃ Fin (k + l) :=
  ((Equiv.sumComm A B).trans (preferFirst f e)).trans (finCongr (Nat.add_comm l k))

/-- 左側を優先する順位表では、右側の候補は左側の候補より下位にある。 -/
private theorem preferFirst_cross {A B : Type*} (e : A ≃ Fin k) (f : B ≃ Fin l)
    (a : A) (b : B) :
    ¬ preferFirst e f (Sum.inr b) < preferFirst e f (Sum.inl a) := by
  change ¬ k + (f b).val < (e a).val
  have := (e a).isLt
  omega

/-- 右側を優先する順位表では、左側の候補は右側の候補より下位にある。 -/
private theorem preferSecond_cross {A B : Type*} (e : A ≃ Fin k) (f : B ≃ Fin l)
    (a : A) (b : B) :
    ¬ preferSecond e f (Sum.inl a) < preferSecond e f (Sum.inr b) := by
  change ¬ l + (e a).val < (f b).val
  have := (f b).isLt
  omega

/-- 市場の所属を区別するラベルを使い、併合市場の順位表を作る。 -/
 noncomputable def combinedRanks (I : SMP k) (J : SMP l) :
    LabeledRanks (I.Man ⊕ J.Man) (I.Woman ⊕ J.Woman) (k + l) where
  men := preferFirst (manLabels I) (manLabels J)
  women := preferFirst (womanLabels I) (womanLabels J)
  manRanking := Sum.elim
    (fun m => preferFirst (manRanks I m) (womanLabels J))
    (fun m => preferSecond (womanLabels I) (manRanks J m))
  womanRanking := Sum.elim
    (fun w => preferFirst (womanRanks I w) (manLabels J))
    (fun w => preferSecond (manLabels I) (womanRanks J w))

/-- 各人が自市場の全員を他市場の全員より好むように併合した市場。 -/
noncomputable def disjointMarket (I : SMP k) (J : SMP l) : SMP (k + l) :=
  (combinedRanks I J).toSMP

/-- 二市場の相手関係をラベル上の全単射として並べる。 -/
 noncomputable def matchingEquiv {I : SMP k} {J : SMP l}
    (μ : I.StableMatching) (ν : J.StableMatching) :
    (I.Man ⊕ J.Man) ≃ (I.Woman ⊕ J.Woman) :=
  Equiv.sumCongr μ.matching.equiv ν.matching.equiv

/-- 二つの市場の安定マッチングを並べたマッチングは、併合後も安定である。 -/
noncomputable def StableMatching.combineStable {I : SMP k} {J : SMP l}
    (μ : I.StableMatching) (ν : J.StableMatching) :
    (I.disjointMarket J).StableMatching := by
  let d := combinedRanks I J
  let p := matchingEquiv μ ν
  refine ⟨d.mkMatching p, d.isStable_mkMatching p ?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact μ.2 a b
    | inr b =>
      exact fun h => preferFirst_cross (manRanks I a) (womanLabels J) _ _ h.1
  | inr a =>
    cases b with
    | inl b =>
      exact fun h => preferSecond_cross (womanLabels I) (manRanks J a) _ _ h.1
    | inr b =>
      exact ν.2 a b

end SMP

end StableMatching


