-- Prove2me | solution 1 for MixedEFM.lemma_4_5
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:40.711832+00:00
-- url     : https://prove2.me/submissions/6511152c-f5e5-4e67-87f3-f26a5463cdad

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

open MixedEFM
noncomputable section

open CookPvsNP Filter

private theorem outputBound (f : List Bool → List Bool) (hf : PolyTimeComputable f) :
    ∃ k : ℕ, ∀ x, (f x).length ≤ x.length + (x.length ^ k + k) + 1 := by
  obtain ⟨Γ,_,ι,ι',M,k,h⟩ := hf
  have step (c : Cfg Γ M.Q) : (M.step c).right.length ≤ c.right.length + 1 := by
    unfold TM.step
    split
    · omega
    · cases hd : M.δ c.state c.head with
      | mk q p =>
        rcases p with ⟨s, _ | _⟩
        · cases c.left <;> simp
        · simp; omega
  have run (c : Cfg Γ M.Q) (n : ℕ) : (M.run n c).right.length ≤ c.right.length + n := by
    induction n with
    | zero => simp [TM.run]
    | succ n ih =>
      rw [TM.run, Function.iterate_succ_apply']
      exact (step (M.run n c)).trans (Nat.succ_le_succ ih)
  refine ⟨k, fun x => ?_⟩
  let n := x.length ^ k + k
  let c := M.init (x.map ι)
  have init : c.right.length ≤ x.length := by simp [c,TM.init]
  have out : (M.output (M.run n c)).length ≤ (M.run n c).right.length + 1 := by
    unfold TM.output
    rw [List.length_reverse]
    exact (List.length_dropWhile_le _ _).trans (by simp)
  rw [show M.output (M.run n c) = _ from (h x).2, List.length_map] at out
  exact out.trans (Nat.succ_le_succ ((run c n).trans (Nat.add_le_add_right init n)))

private theorem grows (k : ℕ) : ∃ n : ℕ, 2 * n + 4 + ((2 * n + 4) ^ k + k) + 1 < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (k+1) (show (1:ℝ) < 2 by norm_num)
  let a := 6 ^ k + k + 7
  have ha : 0 < (a:ℝ) := by dsimp [a]; positivity
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop 1).and
    (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / a by positivity)))).exists
  have hbig : a * n ^ (k+1) < 2 ^ n := by
    have hx : (n : ℝ) ^ (k+1) / 2 ^ n < 1 / a := hlt
    rw [div_lt_div_iff₀ (by positivity) ha, one_mul, mul_comm] at hx
    exact_mod_cast hx
  have hlow : n ≤ n ^ (k+1) := by
    simpa using (Nat.pow_le_pow_right hn (show 1 ≤ k+1 by omega))
  have hh : (2*n+4)^k ≤ 6^k * n^(k+1) := by
    calc
      _ ≤ (6*n)^k := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_succ _))
  refine ⟨n, lt_of_le_of_lt ?_ hbig⟩
  dsimp [a]
  rw [add_mul, add_mul]
  have := Nat.mul_le_mul_left k (hn.trans hlow)
  nlinarith

private def zeroAgents (n : ℕ) : RatInstance := ⟨0,2^n,fun i => Fin.elim0 i⟩

private theorem inputLength (n : ℕ) : (zeroAgents n).code.length = 2*n + 4 := by
  have enc (m : ℕ) : (RatInstance.encNat m).length = m.bits.length * 2 + 1 := by
    unfold RatInstance.encNat
    induction m.bits with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons] at *; omega
  simp [RatInstance.code,zeroAgents,enc,Nat.size_eq_bits_len,Nat.size_pow]
  omega

private theorem outputLength (n : ℕ) (out : BundleState (Fin (zeroAgents n).m))
    (ho : Algorithm2Output (zeroAgents n).toModel out) : 2 ^ n ≤ (bundleStateCode out).length := by
  classical
  obtain ⟨mid,hm,_,ha,_⟩ := ho
  have hm' : mid = algorithm2Initial (zeroAgents n).toModel := by
    rcases hm.cases_tail with h | ⟨_,_,i,_⟩
    · exact h
    · exact Fin.elim0 i
  have he : out = mid := by
    rcases ha.cases_tail with h | ⟨_,_,_,_,_,_,⟨i,_⟩,_⟩
    · exact h
    · exact Fin.elim0 i
  have hc : out.chores = Finset.univ := by
    rw [he,hm']; ext g
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Fin.elim0 i⟩)
      (Finset.mem_univ _)
  have low (xs : List (Fin (zeroAgents n).m)) :
      xs.length ≤ (xs.flatMap fun x => RatInstance.encNat x.val).length := by
    induction xs with
    | nil => simp
    | cons a l ih => simp only [List.flatMap_cons, List.length_cons, List.length_append]
                     have : 1 ≤ (RatInstance.encNat a.val).length := by simp [RatInstance.encNat]
                     omega
  have hl := low out.chores.toList
  rw [Finset.length_toList, hc, Finset.card_univ, Fintype.card_fin] at hl
  unfold bundleStateCode encItemSet
  rw [hc,List.length_append,List.length_append]
  exact hl.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

theorem solution : ¬ (
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item) (out : BundleState Item),
      Algorithm2Output I out →
        (out.chores.Nonempty →
          ∀ S ∈ out.blocks, Bundles.ChoreMaximalWithin I S out.chores) ∧
        (∀ S ∈ out.blocks, ∀ T ∈ out.blocks, S ≠ T →
          Disjoint (Bundles.InterestSet I S) (Bundles.InterestSet I T))) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, ∃ out : BundleState (Fin I.m),
        f I.code = bundleStateCode out ∧ Algorithm2Output I.toModel out) := by
  rintro ⟨_, f, hp, hf⟩
  obtain ⟨k,hk⟩ := outputBound f hp
  obtain ⟨n,hn⟩ := grows k
  obtain ⟨out, hcode, ho⟩ := hf (zeroAgents n)
  have h := hk (zeroAgents n).code
  rw [hcode,inputLength] at h
  exact hn.not_ge ((outputLength n out ho).trans h)
