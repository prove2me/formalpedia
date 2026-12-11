-- Prove2me | Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
-- name    : StableMatchingBounds_Cone_Principal
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:01:37.112988+00:00
-- url     : https://prove2.me/theorems/e5694794-066b-595a-970a-6582a5de3243
-- title:
--   Principal cones and ordered rotations involving one man
-- statement:
--   Defines principal cones and the sorted outward chain for a fixed man, with positive depths numbered from one. kthForMan and kthPrincipal are optional lookups. kthSupport takes the union of participants in the principal cone, with the pointed singleton at zero, and kthSupportSize returns an extended natural to represent missing positive depths.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean#L10-L14, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean#L17-L20, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean#L23-L38, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean#L40-L46
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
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
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 回転 `ρ` 自身と、その方向で `ρ` より前に実行すべき回転からなる主コーン。 -/
noncomputable def Cone.principal {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Cone D dir :=
  LowerSet.Iic ρ

/-- 指定方向にある、男性 `m` を含む回転の型。 -/
abbrev OutwardRotation.ManChain {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :=
  {ρ : OutwardRotation D dir // ρ.toRotation.ContainsMan m}

/-- 同じ男性を含む回転は外向き順序で比較可能である。 -/
instance OutwardRotation.manChainIsTotal {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    IsTotal (OutwardRotation.ManChain D dir m) (· ≤ ·) := by
  constructor
  intro ρ σ
  have h := Rotation.le_total_of_containsMan m ρ.property σ.property
  cases dir with
  | forward =>
    exact h.imp
      (OutwardRotation.forward_le_iff ρ.val σ.val).mpr
      (OutwardRotation.forward_le_iff σ.val ρ.val).mpr
  | backward =>
    exact (or_comm.mp h).imp
      (OutwardRotation.backward_le_iff ρ.val σ.val).mpr
      (OutwardRotation.backward_le_iff σ.val ρ.val).mpr

/-- 男性 `m` を含む回転を外向き順序の昇順に並べたリスト。 -/
noncomputable def OutwardRotation.manChainList {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    List (OutwardRotation.ManChain D dir m) := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  exact (Finset.univ : Finset (OutwardRotation.ManChain D dir m)).sort (· ≤ ·)

/-- 男性 `m` を含む回転のリストは外向き順序で狭義の昇順である。 -/
theorem OutwardRotation.manChainList_sorted_lt {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    (OutwardRotation.manChainList D dir m).Pairwise (· < ·) := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  exact (Finset.pairwise_sort Finset.univ (· ≤ ·)).imp₂
    (fun _ _ => lt_of_le_of_ne) (Finset.sort_nodup Finset.univ (· ≤ ·))

/-- 外向き順序で男性 `m` を含む第 `k` 回転。添字は `1` 始まり。 -/
noncomputable def OutwardRotation.kthForMan {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    ℕ → Option (OutwardRotation.ManChain D dir m)
  | 0 => none
  | k + 1 => (OutwardRotation.manChainList D dir m)[k]?

/-- 添字の小さい回転は、指定方向の外向き順序で狭義に小さい。 -/
theorem OutwardRotation.kthForMan_lt_of_lt {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {ρ σ : OutwardRotation.ManChain D dir m}
    (hij : i < j)
    (hρ : OutwardRotation.kthForMan D dir m i = some ρ)
    (hσ : OutwardRotation.kthForMan D dir m j = some σ) :
    ρ < σ := by
  cases i with
  | zero => simp [OutwardRotation.kthForMan] at hρ
  | succ i =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j =>
      change (OutwardRotation.manChainList D dir m)[i]? = some ρ at hρ
      change (OutwardRotation.manChainList D dir m)[j]? = some σ at hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hρ
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hσ
      exact (OutwardRotation.manChainList_sorted_lt D dir m).sortedLT.strictMono_get
        (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) (Nat.lt_of_succ_lt_succ hij)

/-- 男性 `m` の第 `k` 回転が生成する主コーン。 -/
noncomputable def Cone.kthPrincipal {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) (k : ℕ) :
    Option (Cone D dir) :=
  (OutwardRotation.kthForMan D dir m k).map (fun ρ => Cone.principal ρ.val)

/-- 両方が定義されていれば、先の添字の主コーンは後の添字の主コーンに含まれる。 -/
theorem Cone.kthPrincipal_le_of_le {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {K L : Cone D dir}
    (hij : i ≤ j)
    (hK : Cone.kthPrincipal D dir m i = some K)
    (hL : Cone.kthPrincipal D dir m j = some L) :
    K ≤ L := by
  unfold Cone.kthPrincipal at hK hL
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp hK
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hL
  rcases lt_or_eq_of_le hij with hlt | rfl
  · have hρσ : ρ.val ≤ σ.val := (OutwardRotation.kthForMan_lt_of_lt D dir m hlt hρ hσ).le
    exact fun _ hτ => le_trans hτ hρσ
  · rw [hρ] at hσ
    cases hσ
    exact le_rfl

/-- 第 `k` 主コーンに含まれる `m` の回転は、ちょうど `k` 個である。 -/
theorem Cone.ncard_manChain_kthPrincipal
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} {K : Cone D dir}
    (hK : Cone.kthPrincipal D dir m k = some K) :
    ({ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K} : Set _).ncard = k := by
  classical
  unfold Cone.kthPrincipal at hK
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp hK
  cases k with
  | zero => simp [OutwardRotation.kthForMan] at hρ
  | succ k =>
    let chain := OutwardRotation.manChainList D dir m
    change chain[k]? = some ρ at hρ
    obtain ⟨hk, hρ⟩ := List.getElem?_eq_some_iff.mp hρ
    have hStrict : StrictMono chain.get := fun _ _ h =>
      (OutwardRotation.manChainList_sorted_lt D dir m).sortedLT.strictMono_get h
    let first (i : Fin (k + 1)) := chain.get ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt hk)⟩
    have hFirst : StrictMono first := fun _ _ h => hStrict h
    have hRange : Set.range first =
        {τ : OutwardRotation.ManChain D dir m | τ.val ∈ Cone.principal ρ.val} := by
      ext τ
      constructor
      · rintro ⟨i, rfl⟩
        change first i ≤ ρ
        rw [← hρ]
        exact hStrict.monotone (Nat.le_of_lt_succ i.isLt)
      · intro hτ
        have hMem : τ ∈ chain := by
          letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
          simp [chain, OutwardRotation.manChainList]
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hMem
        have hik : i.val ≤ k := by
          by_contra! h
          have hlt : ρ < τ := by
            rw [← hρ, ← hi]
            exact hStrict h
          exact (not_le_of_gt hlt) hτ
        exact ⟨⟨i.val, Nat.lt_succ_of_le hik⟩, hi⟩
    rw [← hRange]
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using
      Nat.card_congr (Equiv.ofInjective first hFirst.injective).symm

/-- 第 `k` 主コーンの support。`k = 0` では `{m}` とする。 -/
noncomputable def Cone.kthSupport {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    ℕ → Option (Set smp.Man)
  | 0 => some {m}
  | k + 1 => (Cone.kthPrincipal D dir m (k + 1)).map Cone.support

/-- 第 `k` support のサイズ。support が未定義なら無限大とする。 -/
noncomputable def Cone.kthSupportSize {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) : ℕ∞ :=
  match Cone.kthSupport D dir m k with
  | some S => S.encard
  | none => ⊤

/-- 第1回転の参加者の主コーンが本人を含まなければ、包含により support が少なくとも1人増える。 -/
theorem Cone.kthPrincipal_le_first_of_not_mem_support
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (h v : smp.Man) {k : ℕ}
    {τ : OutwardRotation.ManChain D dir h} {L : Cone D dir}
    (hk : 0 < k)
    (hτ : OutwardRotation.kthForMan D dir h 1 = some τ)
    (hv : τ.val.toRotation.ContainsMan v)
    (hL : Cone.kthPrincipal D dir v k = some L)
    (hh : h ∉ L.support) :
    L ≤ Cone.principal τ.val ∧
      Cone.kthSupportSize D dir v k + 1 ≤ Cone.kthSupportSize D dir h 1 := by
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hL
  have hLe : σ.val ≤ τ.val := by
    rcases (OutwardRotation.manChainIsTotal D dir v).total σ ⟨τ.val, hv⟩ with hLe | hLe
    · exact hLe
    · exact (hh ⟨τ.val, hLe, τ.property⟩).elim
  have hSub : Cone.principal σ.val ≤ Cone.principal τ.val :=
    fun _ hπ => le_trans hπ hLe
  have hInsert : insert h (Cone.principal σ.val).support ⊆ (Cone.principal τ.val).support :=
    Set.insert_subset ⟨τ.val, le_rfl, τ.property⟩ (Cone.support_mono hSub)
  have hSupportV : Cone.kthSupport D dir v k = some (Cone.principal σ.val).support := by
    cases k with
    | zero => omega
    | succ k => simp [Cone.kthSupport, Cone.kthPrincipal, hσ]
  have hSupportH : Cone.kthSupport D dir h 1 = some (Cone.principal τ.val).support := by
    simp [Cone.kthSupport, Cone.kthPrincipal, hτ]
  refine ⟨hSub, ?_⟩
  simp only [Cone.kthSupportSize, hSupportV, hSupportH]
  rw [← Set.encard_insert_of_notMem hh]
  exact Set.encard_mono hInsert

end StableMatchingBounds


