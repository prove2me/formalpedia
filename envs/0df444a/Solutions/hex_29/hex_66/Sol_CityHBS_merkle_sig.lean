-- Prove2me | solution 1 for CityHBS.merkle_sig
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T02:16:13.872155+00:00
-- url     : https://prove2.me/submissions/2514aa20-ba70-40be-acf2-ea4e899403e3

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

variable {Y : Type} (h : Y → Y → Y)

lemma root_succ (d : ℕ) (L : Leaf (d + 1) → Y) (b : Bool) :
    root h (d + 1) L = if b then h (root h d fun p => L (Fin.cons (!b) p))
        (root h d fun p => L (Fin.cons b p))
      else h (root h d fun p => L (Fin.cons b p)) (root h d fun p => L (Fin.cons (!b) p)) := by
  cases b <;> rfl

lemma climb_auth : ∀ (d : ℕ) (L : Leaf d → Y) (j : Leaf d),
    climb h d (L j) j (authPath h d L j) = root h d L
  | 0, L, j => by
    simp only [climb, root]; congr 1; funext i; exact i.elim0
  | d + 1, L, j => by
    have ih := climb_auth d (fun p => L (Fin.cons (j 0) p)) (Fin.tail j)
    simp only [Fin.cons_self_tail] at ih
    simp only [climb, authPath, Fin.cons_zero, Fin.tail_cons]
    rw [ih, root_succ h d L (j 0)]

lemma extract_spec [DecidableEq Y] : ∀ (d : ℕ) (L : Leaf d → Y) (v : Y) (j : Leaf d)
    (s : Fin d → Y), climb h d v j s = root h d L → v ≠ L j →
      ∃ a b, extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2
  | 0, L, v, j, s, hc, hv => by
    exfalso; apply hv
    simp only [climb, root] at hc; rw [hc]; congr 1; funext i; exact i.elim0
  | d + 1, L, v, j, s, hc, hv => by
    simp only [extract]
    set r := climb h d v (Fin.tail j) (Fin.tail s)
    set sub : Leaf d → Y := fun p => L (Fin.cons (j 0) p)
    set sib := root h d fun p => L (Fin.cons (!(j 0)) p)
    have hca : h (if j 0 = true then (s 0, r) else (r, s 0)).1
        (if j 0 = true then (s 0, r) else (r, s 0)).2 = climb h (d + 1) v j s := by
      simp only [climb]; split_ifs <;> rfl
    have hcb : h (if j 0 = true then (sib, root h d sub) else (root h d sub, sib)).1
        (if j 0 = true then (sib, root h d sub) else (root h d sub, sib)).2 =
        root h (d + 1) L := by
      rw [root_succ h d L (j 0)]; split_ifs <;> rfl
    by_cases hne : (if j 0 = true then (s 0, r) else (r, s 0)) ≠
        (if j 0 = true then (sib, root h d sub) else (root h d sub, sib))
    · rw [if_pos hne]; exact ⟨_, _, rfl, hne, by rw [hca, hcb, hc]⟩
    · rw [if_neg hne]; push_neg at hne
      apply extract_spec d sub v (Fin.tail j) (Fin.tail s)
      · by_cases hj : j 0 = true
        · simp only [hj, if_true, Prod.mk.injEq] at hne; exact hne.2
        · simp only [Bool.not_eq_true] at hj
          simp only [hj, Bool.false_eq_true, if_false, Prod.mk.injEq] at hne; exact hne.1
      · intro e; apply hv; rw [e]; simp only [sub, Fin.cons_self_tail]

theorem merkle_tree' [DecidableEq Y] (d : ℕ) (L : Leaf d → Y) :
    (∀ j, climb h d (L j) j (authPath h d L j) = root h d L) ∧
    (∀ (v : Y) (j : Leaf d) (s : Fin d → Y), climb h d v j s = root h d L → v ≠ L j →
      ∃ a b, extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2) :=
  ⟨climb_auth h d L, extract_spec h d L⟩

end CityHBS

namespace CityHBS

variable {S : OTS} {Y : Type} {d : ℕ} (h : Y → Y → Y) (A : MForger S (Y := Y) d)

lemma hist_succ (ω : A.Ω) (L : Leaf d → Y) (ans : Leaf d → S.Msg → S.Sig × S.PK) (k : ℕ) :
    hist h A ω L ans (k + 1) = hist h A ω L ans k ++
      [((A.query ω (root h d L) (hist h A ω L ans k)).1,
        (A.query ω (root h d L) (hist h A ω L ans k)).2,
        ((A.query ω (root h d L) (hist h A ω L ans k)).1,
         (ans (A.query ω (root h d L) (hist h A ω L ans k)).1
           (A.query ω (root h d L) (hist h A ω L ans k)).2).1,
         (ans (A.query ω (root h d L) (hist h A ω L ans k)).1
           (A.query ω (root h d L) (hist h A ω L ans k)).2).2,
         authPath h d L (A.query ω (root h d L) (hist h A ω L ans k)).1))] := rfl

/-- histories agree if the answers agree on every entry of one of them. -/
lemma hist_congr (ω : A.Ω) (L : Leaf d → Y) (ans₁ ans₂ : Leaf d → S.Msg → S.Sig × S.PK) :
    ∀ k, (∀ e ∈ hist h A ω L ans₁ k, ans₂ e.1 e.2.1 = ans₁ e.1 e.2.1) →
      hist h A ω L ans₂ k = hist h A ω L ans₁ k
  | 0, _ => rfl
  | k + 1, hyp => by
    have ih := hist_congr ω L ans₁ ans₂ k (fun e he => hyp e (by
      rw [hist_succ]; exact List.mem_append_left _ he))
    have hlast := hyp _ (by rw [hist_succ]; exact List.mem_append_right _ (List.mem_singleton_self _))
    rw [hist_succ, hist_succ, ih]
    simp only at hlast
    rw [hlast]

/-- the first query at leaf `j₀` does not depend on how `j₀` is answered. -/
lemma hist_find (ω : A.Ω) (L : Leaf d → Y) (ans₁ ans₂ : Leaf d → S.Msg → S.Sig × S.PK)
    (j₀ : Leaf d) (hag : ∀ j m, j ≠ j₀ → ans₁ j m = ans₂ j m) : ∀ k,
    ((hist h A ω L ans₁ k).find? (fun e => decide (e.1 = j₀)) = none ∧
      (hist h A ω L ans₂ k).find? (fun e => decide (e.1 = j₀)) = none ∧
      hist h A ω L ans₁ k = hist h A ω L ans₂ k) ∨
    (∃ m, ((hist h A ω L ans₁ k).find? (fun e => decide (e.1 = j₀))).map (·.2.1) = some m ∧
      ((hist h A ω L ans₂ k).find? (fun e => decide (e.1 = j₀))).map (·.2.1) = some m)
  | 0 => Or.inl ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    rcases hist_find ω L ans₁ ans₂ j₀ hag k with ⟨n1, n2, heq⟩ | ⟨m, s1, s2⟩
    · rw [hist_succ, hist_succ, List.find?_append, List.find?_append, n1, n2, ← heq]
      simp only [Option.none_or, List.find?_singleton]
      by_cases hj : (A.query ω (root h d L) (hist h A ω L ans₁ k)).1 = j₀
      · right; refine ⟨(A.query ω (root h d L) (hist h A ω L ans₁ k)).2, ?_, ?_⟩ <;> simp [hj]
      · left
        refine ⟨by simp [hj], by simp [hj], ?_⟩
        rw [hag _ _ hj]
    · right; refine ⟨m, ?_, ?_⟩
      · rw [hist_succ, List.find?_append]
        cases hf : (hist h A ω L ans₁ k).find? (fun e => decide (e.1 = j₀))
        · rw [hf] at s1; simp at s1
        · rw [hf] at s1; simpa using s1
      · rw [hist_succ, List.find?_append]
        cases hf : (hist h A ω L ans₂ k).find? (fun e => decide (e.1 = j₀))
        · rw [hf] at s2; simp at s2
        · rw [hf] at s2; simpa using s2

end CityHBS

namespace CityHBS

open Finset

variable {S : OTS} {Y : Type} [DecidableEq Y] {d : ℕ} (h : Y → Y → Y) (g : S.PK → Y)
  (A : MForger S (Y := Y) d)

/-- the Merkle forger wins at leaf `j₀` with the honest public key of that leaf. -/
def Good (ω : A.Ω) (κ : Leaf d → S.Rk) (j₀ : Leaf d) : Prop :=
  mwins h g A (ω, κ) ∧
  (A.forge ω (root h d (leaves g κ)) (hist h A ω (leaves g κ) (honest κ) A.q)).2.1 = j₀ ∧
  (A.forge ω (root h d (leaves g κ)) (hist h A ω (leaves g κ) (honest κ) A.q)).2.2.2.1 =
    S.pk (κ j₀)

lemma simLeaves_eq (κ : Leaf d → S.Rk) (j₀ : Leaf d) (rk : S.Rk) :
    simLeaves g κ j₀ (S.pk rk) = leaves g (Function.update κ j₀ rk) := by
  funext j; by_cases hj : j = j₀
  · subst hj; simp [simLeaves, leaves]
  · simp [simLeaves, leaves, hj]

lemma simAns_agree (κ : Leaf d → S.Rk) (j₀ : Leaf d) (rk : S.Rk) (σ : S.Sig) :
    ∀ j m, j ≠ j₀ → simAns κ j₀ (S.pk rk) σ j m = honest (Function.update κ j₀ rk) j m := by
  intro j m hj; simp [simAns, honest, hj]

lemma good_ots (ω : A.Ω) (κ : Leaf d → S.Rk) (j₀ : Leaf d) (rk : S.Rk)
    (hg : Good h g A ω (Function.update κ j₀ rk) j₀) :
    otsWins S (otsRed h g A) ((ω, j₀, κ), rk) := by
  classical
  set κ' := Function.update κ j₀ rk with hκ'
  set L := leaves g κ'
  set H := hist h A ω L (honest κ') A.q with hH
  obtain ⟨hw, hj, hpk⟩ := hg
  obtain ⟨hnd, hfresh, hv⟩ := hw
  simp only at hnd hfresh hv
  -- the query of the reduction
  have hq : (otsRed h g A).query (ω, j₀, κ) (S.pk rk) =
      (H.find? (fun e => decide (e.1 = j₀))).map (·.2.1) := by
    show ((hist h A ω (simLeaves g κ j₀ (S.pk rk)) (simAns κ j₀ (S.pk rk) S.sig0) A.q).find?
      (fun e => decide (e.1 = j₀))).map (·.2.1) = _
    rw [simLeaves_eq]
    rcases hist_find h A ω L (simAns κ j₀ (S.pk rk) S.sig0) (honest κ') j₀
        (simAns_agree κ j₀ rk S.sig0) A.q with ⟨n1, n2, -⟩ | ⟨m, s1, s2⟩
    · rw [n1, n2]
    · rw [s1, s2]
  -- the history the reduction feeds to the forger equals the real one
  have hsim : ∀ σ₀ : S.Sig,
      (∀ e ∈ H, e.1 = j₀ → σ₀ = S.sign rk e.2.1) →
      hist h A ω L (simAns κ j₀ (S.pk rk) σ₀) A.q = H := by
    intro σ₀ hσ
    apply hist_congr
    intro e he
    by_cases hej : e.1 = j₀
    · rw [hσ e he hej]; simp [simAns, honest, hej, κ']
    · exact simAns_agree κ j₀ rk σ₀ _ _ hej
  have hsig : ∀ e ∈ H, e.1 = j₀ →
      ((H.find? (fun e => decide (e.1 = j₀))).map (·.2.1)).map (S.sign rk) =
        some (S.sign rk e.2.1) := by
    intro e he hej
    cases hf : H.find? (fun e => decide (e.1 = j₀)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hej) (hf e he)
    | some e' =>
      have he' := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      have : e' = e := List.inj_on_of_nodup_map hnd he' he (by rw [hp, hej])
      subst this; rfl
  set σo := ((otsRed h g A).query (ω, j₀, κ) (S.pk rk)).map (S.sign rk) with hσo
  have hhist : hist h A ω L (simAns κ j₀ (S.pk rk) (σo.getD S.sig0)) A.q = H := by
    apply hsim
    intro e he hej
    rw [hσo, hq, hsig e he hej]; rfl
  have hforge : (otsRed h g A).forge (ω, j₀, κ) (S.pk rk) σo =
      ((A.forge ω (root h d L) H).1, (A.forge ω (root h d L) H).2.2.1) := by
    show (let L' := simLeaves g κ j₀ (S.pk rk)
      let o := A.forge ω (root h d L')
        (hist h A ω L' (simAns κ j₀ (S.pk rk) (σo.getD S.sig0)) A.q)
      (o.1, o.2.2.1)) = _
    simp only
    rw [simLeaves_eq, hhist]
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [hforge]
    rw [hq] at hm
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨e, he, rfl⟩ := hm
    exact (hfresh e (List.mem_of_find?_eq_some he)).symm
  · rw [hforge]
    have h1 := hv.1
    rw [hpk] at h1
    simpa [κ'] using h1

lemma win_split (ω : A.Ω) (κ : Leaf d → S.Rk) (hw : mwins h g A (ω, κ)) :
    (∃ j₀, Good h g A ω κ j₀) ∨ IsCollision h g (crRed h g A (ω, κ)) := by
  classical
  set L := leaves g κ
  set o := A.forge ω (root h d L) (hist h A ω L (honest κ) A.q) with ho
  by_cases hpk : o.2.2.2.1 = S.pk (κ o.2.1)
  · exact Or.inl ⟨o.2.1, hw, rfl, hpk⟩
  · right
    have hv := hw.2.2
    simp only at hv
    unfold crRed
    simp only
    rw [← ho]
    by_cases hL : g o.2.2.2.1 = L o.2.1
    · rw [if_pos hL]
      exact ⟨hpk, hL⟩
    · rw [if_neg hL]
      obtain ⟨a, b, he, hab, hh⟩ :=
        extract_spec h d L (g o.2.2.2.1) o.2.1 o.2.2.2.2 hv.2 hL
      rw [he]
      exact ⟨hab, hh⟩

def updEquiv (j₀ : Leaf d) : ((Leaf d → S.Rk) × S.Rk) ≃ ((Leaf d → S.Rk) × S.Rk) where
  toFun p := (Function.update p.1 j₀ p.2, p.1 j₀)
  invFun p := (Function.update p.1 j₀ p.2, p.1 j₀)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem merkle_sig' : advMerkle h g A ≤ 2 ^ d * advOTS S (otsRed h g A) + advCR h g A := by
  classical
  let I : Prop → ℝ := fun p => if p then 1 else 0
  have hI : ∀ p, 0 ≤ I p := by intro p; simp only [I]; split_ifs <;> norm_num
  have hI1 : ∀ p, I p ≤ 1 := by intro p; simp only [I]; split_ifs <;> norm_num
  set K := Leaf d → S.Rk
  -- pointwise split
  have p1 : ∀ (ω : A.Ω) (κ : K), I (mwins h g A (ω, κ)) ≤
      I (IsCollision h g (crRed h g A (ω, κ))) + ∑ j₀ : Leaf d, I (Good h g A ω κ j₀) := by
    intro ω κ
    by_cases hw : mwins h g A (ω, κ)
    · rcases win_split h g A ω κ hw with ⟨j₀, hj⟩ | hc
      · have : I (Good h g A ω κ j₀) = 1 := if_pos hj
        have hs := single_le_sum (f := fun j => I (Good h g A ω κ j)) (fun j _ => hI _)
          (mem_univ j₀)
        simp only [I, if_pos hw] at *
        linarith [hI (IsCollision h g (crRed h g A (ω, κ)))]
      · have : I (IsCollision h g (crRed h g A (ω, κ))) = 1 := if_pos hc
        have := sum_nonneg (fun j (_ : j ∈ univ) => hI (Good h g A ω κ j))
        simp only [I, if_pos hw] at *
        linarith
    · simp only [I, if_neg hw]
      have := sum_nonneg (fun j (_ : j ∈ univ) => hI (Good h g A ω κ j))
      linarith [hI (IsCollision h g (crRed h g A (ω, κ)))]
  -- per (ω, j₀): OTS wins ≥ |Rk| * goods
  have p2 : ∀ (ω : A.Ω) (j₀ : Leaf d),
      (Fintype.card S.Rk : ℝ) * ∑ κ : K, I (Good h g A ω κ j₀) ≤
      ∑ p : K × S.Rk, I (otsWins S (otsRed h g A) ((ω, j₀, p.1), p.2)) := by
    intro ω j₀
    calc (Fintype.card S.Rk : ℝ) * ∑ κ : K, I (Good h g A ω κ j₀)
        = ∑ p : K × S.Rk, I (Good h g A ω p.1 j₀) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [Finset.mul_sum]
      _ = ∑ p : K × S.Rk, I (Good h g A ω (Function.update p.1 j₀ p.2) j₀) :=
          (Equiv.sum_comp (updEquiv j₀) (fun q => I (Good h g A ω q.1 j₀))).symm
      _ ≤ _ := by
          apply sum_le_sum; intro p _
          by_cases hg : Good h g A ω (Function.update p.1 j₀ p.2) j₀
          · simp only [I, if_pos hg]; rw [if_pos (good_ots h g A ω p.1 j₀ p.2 hg)]
          · simp only [I, if_neg hg]; split_ifs <;> norm_num
  have tot : ∑ w : A.Ω × K, I (mwins h g A w) ≤
      ∑ w : A.Ω × K, I (IsCollision h g (crRed h g A w)) +
      (∑ w : (otsRed h g A).Ω × S.Rk, I (otsWins S (otsRed h g A) w)) /
        (Fintype.card S.Rk : ℝ) := by
    have hR : (0:ℝ) < Fintype.card S.Rk := by exact_mod_cast Fintype.card_pos
    calc ∑ w : A.Ω × K, I (mwins h g A w)
        ≤ ∑ w : A.Ω × K, (I (IsCollision h g (crRed h g A w)) +
            ∑ j₀ : Leaf d, I (Good h g A w.1 w.2 j₀)) := sum_le_sum fun w _ => p1 w.1 w.2
      _ = _ := by rw [sum_add_distrib]
      _ ≤ _ := by
          gcongr
          rw [le_div_iff₀ hR, mul_comm, Fintype.sum_prod_type, Finset.mul_sum]
          calc ∑ ω : A.Ω, (Fintype.card S.Rk : ℝ) * ∑ κ : K, ∑ j₀, I (Good h g A (ω, κ).1 (ω, κ).2 j₀)
              = ∑ ω : A.Ω, ∑ j₀ : Leaf d, (Fintype.card S.Rk : ℝ) * ∑ κ : K, I (Good h g A ω κ j₀) := by
                apply sum_congr rfl; intro ω _
                rw [Finset.sum_comm, Finset.mul_sum]
            _ ≤ ∑ ω : A.Ω, ∑ j₀ : Leaf d, ∑ p : K × S.Rk,
                  I (otsWins S (otsRed h g A) ((ω, j₀, p.1), p.2)) := by
                gcongr with ω _ j₀ _; exact p2 ω j₀
            _ = _ := by
                symm
                rw [Fintype.sum_prod_type]
                show ∑ x : A.Ω × Leaf d × K, _ = _
                simp only [Fintype.sum_prod_type]
  have hR : (0:ℝ) < Fintype.card S.Rk := by exact_mod_cast Fintype.card_pos
  have hΩ : (0:ℝ) < Fintype.card A.Ω := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have cL : (Fintype.card (Leaf d) : ℝ) = 2 ^ d := by
    simp [Leaf, Fintype.card_fun]
  have c1 : (Fintype.card (A.Ω × K) : ℝ) = Fintype.card A.Ω * Fintype.card K := by
    rw [Fintype.card_prod]; push_cast; ring
  have c2 : (Fintype.card ((otsRed h g A).Ω × S.Rk) : ℝ) =
      Fintype.card A.Ω * (2 ^ d * (Fintype.card K * Fintype.card S.Rk)) := by
    show (Fintype.card ((A.Ω × Leaf d × K) × S.Rk) : ℝ) = _
    rw [← cL]; simp only [Fintype.card_prod]; push_cast; ring
  have e1 : advMerkle h g A = (∑ w : A.Ω × K, I (mwins h g A w)) /
      (Fintype.card A.Ω * Fintype.card K) := by
    unfold advMerkle prob; rw [← c1]; congr 1
    rw [Finset.sum_boole]
  have e2 : advCR h g A = (∑ w : A.Ω × K, I (IsCollision h g (crRed h g A w))) /
      (Fintype.card A.Ω * Fintype.card K) := by
    unfold advCR prob; rw [← c1]; congr 1
    rw [Finset.sum_boole]
  have e3 : advOTS S (otsRed h g A) = (∑ w : (otsRed h g A).Ω × S.Rk,
      I (otsWins S (otsRed h g A) w)) /
      (Fintype.card A.Ω * (2 ^ d * (Fintype.card K * Fintype.card S.Rk))) := by
    unfold advOTS prob; rw [← c2]; congr 1
    rw [Finset.sum_boole]
  rw [e1, e2, e3]
  set T := ∑ w : (otsRed h g A).Ω × S.Rk, I (otsWins S (otsRed h g A) w)
  have key : 2 ^ d * (T / (↑(Fintype.card A.Ω) * (2 ^ d * (↑(Fintype.card K) *
      ↑(Fintype.card S.Rk))))) = T / ↑(Fintype.card S.Rk) /
      (↑(Fintype.card A.Ω) * ↑(Fintype.card K)) := by
    field_simp
  rw [key, ← add_div, add_comm]
  gcongr

end CityHBS

theorem solution (S : CityHBS.OTS) {Y : Type} [DecidableEq Y] (d : ℕ) (h : Y → Y → Y)
    (g : S.PK → Y) (A : CityHBS.MForger S (Y := Y) d) :
    CityHBS.advMerkle h g A ≤ 2 ^ d * CityHBS.advOTS S (CityHBS.otsRed h g A) + CityHBS.advCR h g A :=
  CityHBS.merkle_sig' h g A
