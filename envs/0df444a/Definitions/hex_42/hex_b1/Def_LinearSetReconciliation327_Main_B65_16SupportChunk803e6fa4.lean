-- Prove2me | Definitions.hex_42.hex_b1.Def_LinearSetReconciliation327_Main_B65_16SupportChunk803e6fa4
-- name    : LinearSetReconciliation327_Main_B65_16SupportChunk803e6fa4
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T11:26:39.142971+00:00
-- url     : https://prove2.me/theorems/42b1a1dc-b33f-515b-885f-6e3e2aaed0f8
-- title:
--   Theorem 6.5 supporting machine proof B65_16SupportChunk803e6fa4
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_f7.hex_f6.Def_LinearSetReconciliation327_Main_B65_13
set_option autoImplicit false

section S_HintActualNodeInfo20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

structure HintActualNodeInput (P : HintParams) (root : ℕ) (info : HintNodeInfo) : Prop where
  positive : 0 < info.universeSize
  size : info.universeSize ≤ root
  capacity : info.residualCapacity ≤ info.universeSize
  row : ∀ X Y, info.rowParams = some (X, Y) →
    P.NodeArgs info.universeSize X Y ∧ P.NonLeaf info.universeSize X Y

theorem hintActualTreeInfo (P : HintParams) (CR : CRFamily) (fuel : ℕ) :
    ∀ N X Y T, P.NodeArgs N X Y → P.tree fuel N X Y = some T →
      ∃ hT : IsSchemeTree P T, T.N = N ∧ Node.WF T X Y ∧
        ∀ node seed, ∀ info ∈ hintNodeInfos CR hT node seed, HintActualNodeInput P N info := by
  induction fuel with
  | zero => intro N X Y T _ hTree; simp [HintParams.tree] at hTree
  | succ f ih =>
    intro N X Y T hArgs hTree
    have hN : 0 < N := hArgs.2.2.1
    have hL : 1 ≤ P.lgn := one_le_lg hArgs.1
    simp only [HintParams.tree] at hTree
    cases hRule : P.rule N X Y
    · simp only [hRule, Option.some.injEq] at hTree
      subst T
      refine ⟨.cr N (HintParams.D N X Y), rfl, ⟨min_le_left _ _, le_rfl⟩, ?_⟩
      intro node seed info hInfo
      simp only [hintNodeInfos, List.mem_singleton] at hInfo
      subst info
      exact ⟨hN, le_rfl, min_le_left _ _, fun _ _ he => by cases he⟩
    · simp only [hRule, Option.some.injEq] at hTree
      subst T
      refine ⟨.cr N (HintParams.D N X Y), rfl, ⟨min_le_left _ _, le_rfl⟩, ?_⟩
      intro node seed info hInfo
      simp only [hintNodeInfos, List.mem_singleton] at hInfo
      subst info
      exact ⟨hN, le_rfl, min_le_left _ _, fun _ _ he => by cases he⟩
    · simp only [hRule] at hTree
      obtain ⟨child, hSome, hTree⟩ := Option.map_eq_some_iff.mp hTree
      subst T
      let sch := P.scheme N X Y
      let Xs := fun s : Fin sch.ℓ => P.capX N X Y s.val
      let Ys := fun s : Fin sch.ℓ => P.capY N X Y s.val
      let t := P.resid N X Y
      have hY : 1 ≤ Y := one_le_Y_of_recursive hL (rule_recursive_spec hRule).1 (rule_recursive_spec hRule).2.2
      have hm : sch.m = Y := (rule_recursive_spec hRule).2.2
      have hYN := hArgs.2.2.2.2.2
      have ready (s : Fin sch.ℓ) :
          ∃ hc : IsSchemeTree P (child s), (child s).N = Y ∧ Node.WF (child s) (Xs s) (Ys s) ∧
            ∀ node seed, ∀ info ∈ hintNodeInfos CR hc node seed, HintActualNodeInput P Y info :=
        ih Y (Xs s) (Ys s) (child s)
          ⟨hArgs.1, hArgs.2.1, hY, hYN.trans hArgs.2.2.2.1, min_le_left _ _, min_le_left _ _⟩
          (allSome_spec _ _ hSome s)
      let hc := fun s => Classical.choose (ready s)
      have ht : t ≤ N := min_le_left _ _
      refine ⟨.recursive N X Y t Xs Ys child hc, rfl,
        ⟨ht, fun s => ⟨(Classical.choose_spec (ready s)).1.trans hm.symm,
          (Classical.choose_spec (ready s)).2.1⟩⟩, ?_⟩
      intro node seed info hMem
      rw [hintNodeInfos, List.mem_cons] at hMem
      rcases hMem with he | hi
      · subst info
        refine ⟨hN, le_rfl, ht, ?_⟩
        intro X' Y' hXY
        have e : (X, Y) = (X', Y') := Option.some.inj hXY
        cases e
        exact ⟨hArgs, Or.inl hRule⟩
      · obtain ⟨block, hb, ha⟩ := List.mem_flatten.mp hi
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hb
        have hChild := (Classical.choose_spec (ready s)).2.2 _ _ info ha
        exact ⟨hChild.positive, hChild.size.trans hYN, hChild.capacity, hChild.row⟩
    · simp only [hRule, Option.some.injEq] at hTree
      subst T
      have ht : P.resid N X Y ≤ N := min_le_left _ _
      refine ⟨.direct N X Y (P.resid N X Y), rfl, ht, ?_⟩
      intro node seed info hMem
      simp only [hintNodeInfos, List.mem_singleton] at hMem
      subst info
      refine ⟨hN, le_rfl, ht, ?_⟩
      intro X' Y' hXY
      have e : (X, Y) = (X', Y') := Option.some.inj hXY
      cases e
      exact ⟨hArgs, Or.inr hRule⟩

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintActualTreeInfo
end S_HintActualNodeInfo20261120
section S_HintCRNodeCostCap20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintCRNodeBudget_le (S : CRSourceBundle) {n N t : ℕ}
    (hN : 1 ≤ N) (ht : t ≤ N) (hn : N ≤ n) :
    (hintCRNodeBudget S N t : ℝ) ≤ (33 * S.K + 184) * (N : ℝ) * lg ((n : ℝ) + 2) ^ 2 := by
  let L := lg ((n : ℝ) + 2)
  have hL : 1 ≤ L := by
    have he : lg (2 : ℝ) = 1 := lg_two
    rw [← he]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hL0 : 0 ≤ L := by linarith
  have hlog (m : ℕ) (hm : m ≤ n) : 0 ≤ lg ((m : ℝ) + 2) ∧ lg ((m : ℝ) + 2) ≤ L := by
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hm 2
    exact ⟨Real.logb_nonneg (by norm_num) (by norm_cast; omega), Real.logb_le_logb_of_le (b := 2) (by norm_num) h1 h2⟩
  obtain ⟨hN0, hNL⟩ := hlog N hn
  obtain ⟨ht0, htL⟩ := hlog t (ht.trans hn)
  have htR : (t : ℝ) ≤ N := by exact_mod_cast ht
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hNL2 : 1 ≤ (N : ℝ) * L ^ 2 := one_le_mul_of_one_le_of_one_le hNR hL2
  have hUnit : (N : ℝ) ≤ (N : ℝ) * L ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg N)
  have hSyndrome : ((S.data N t).R : ℝ) ≤ S.K * ((N : ℝ) * L ^ 2) := by
    have hK : 0 ≤ S.K := S.K_pos.le
    apply ((S.spec N t hN ht).2.2.1).trans
    gcongr
  have hSteps : (crSourceSteps S N t : ℝ) ≤ S.K * ((N : ℝ) * L ^ 2) + 1 := by
    have hMax : max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((N : ℝ) + 2)) ≤ (N : ℝ) * L ^ 2 := by
      apply max_le hNL2
      rw [pow_two, ← mul_assoc]
      gcongr
    have hNonneg : 0 ≤ S.K * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((N : ℝ) + 2)) :=
      mul_nonneg S.K_pos.le (le_trans (by norm_num) (le_max_left _ _))
    exact (Nat.ceil_lt_add_one hNonneg).le.trans (by
      have hh := mul_le_mul_of_nonneg_left hMax S.K_pos.le
      linarith)
  unfold hintCRNodeBudget
  push_cast
  change _ ≤ (33 * S.K + 184) * (N : ℝ) * L ^ 2
  nlinarith [hSyndrome, hSteps, hNL2, hUnit]

theorem hintCRSpill_le (S : CRSourceBundle) {n N t : ℕ}
    (hN : 1 ≤ N) (ht : t ≤ N) (hn : N ≤ n) :
    2 ^ ((S.data N t).W + 1) ≤ 2 * (n + 2) ^ ⌈S.cW⌉₊ := by
  let w := (S.data N t).W
  let C := ⌈S.cW⌉₊
  have hLogle : lg ((N : ℝ) + 2) ≤ lg ((n : ℝ) + 2) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 2)
  have hLogpos : 0 ≤ lg ((n : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by norm_cast; omega)
  have hWord : (w : ℝ) ≤ lg ((n : ℝ) + 2) * (C : ℝ) := by
    calc
      _ ≤ S.cW * lg ((N : ℝ) + 2) := (S.spec N t hN ht).1.2.2
      _ ≤ S.cW * lg ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left hLogle S.cW_pos.le
      _ ≤ (C : ℝ) * lg ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hLogpos
      _ = _ := mul_comm _ _
  have hPow : (2 : ℝ) ^ (w : ℝ) ≤ (2 : ℝ) ^ (lg ((n : ℝ) + 2) * (C : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hWord
  unfold lg at hPow
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (by positivity),
    Real.rpow_natCast, Real.rpow_natCast] at hPow
  have hNat : 2 ^ w ≤ (n + 2) ^ C := by exact_mod_cast hPow
  exact (pow_succ' 2 w) ▸ (Nat.mul_le_mul_left 2 hNat)

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintCRNodeBudget_le
#print axioms LinearSetReconciliation327.Main.hintCRSpill_le
end S_HintCRNodeCostCap20261120


