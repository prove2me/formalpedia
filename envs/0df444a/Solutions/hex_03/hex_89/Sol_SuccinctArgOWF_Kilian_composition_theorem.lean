-- Prove2me | solution 1 for SuccinctArgOWF.Kilian.composition_theorem
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:17:57.808574+00:00
-- url     : https://prove2.me/submissions/00fe58aa-9a6c-4dfd-8924-5e466e364315
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fa.hex_87.Def_SuccinctArgOWF_Kilian_Recursive
import Theorems.hex_4a.hex_9e.Thm_SuccinctArgOWF_Kilian_lemma_5_4

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Comp

open SuccinctArgOWF.Kilian

theorem decAux_enc (s : Str) (rest cur : Str) :
    decAux (encStr s ++ rest) cur = (decAux rest []).map ((cur.reverse ++ s) :: ·) := by
  induction s generalizing cur with
  | nil => simp [encStr, decAux]
  | cons b s ih =>
    have : encStr (b :: s) ++ rest = true :: b :: (encStr s ++ rest) := by
      simp [encStr]
    rw [this, decAux, ih]
    simp

theorem decList_encList (l : List Str) : decList (encList l) = some l := by
  unfold decList
  induction l with
  | nil => simp [encList, decAux]
  | cons s l ih =>
    have : encList (s :: l) = encStr s ++ encList l := by simp [encList]
    rw [this, decAux_enc, ih]
    simp

variable (Ci Co : ICommit) (J : ℕ → ℕ → ℕ × ℕ)

theorem split_join (i : Fin Ci.ℓ) (j : Fin Co.ℓ) : splitIdx (joinIdx i j) = (i, j) := by
  unfold splitIdx joinIdx; simp

theorem join_split (k : Fin (Ci.ℓ * Co.ℓ)) : joinIdx (splitIdx k).1 (splitIdx k).2 = k := by
  unfold splitIdx joinIdx; exact finProdFinEquiv.apply_symm_apply k

theorem join_val (i : Fin Ci.ℓ) (j : Fin Co.ℓ) : (joinIdx i j).1 = j.1 + Co.ℓ * i.1 := rfl

/-- Decoded inner coins and outer coins. -/
theorem coins_dec (s : (constr53 Ci Co J).Coins) (i : Fin Ci.ℓ) (j : Fin Co.ℓ) (hj : j.1 = 0) :
    ∃ (r : ↥(Ci.R i)) (ρ : ↥(Co.R j)), (constr53 Ci Co J).cs s (joinIdx i j) = encList [r.1, ρ.1] := by
  obtain ⟨x, hx, h⟩ : ∃ x, x = (s (joinIdx i j)).1 ∧ x ∈ (constr53 Ci Co J).R (joinIdx i j) :=
    ⟨_, rfl, (s (joinIdx i j)).2⟩
  have e : (constr53 Ci Co J).R (joinIdx i j) =
      ((Ci.R i) ×ˢ (Co.R j)).image fun p => encList [p.1, p.2] := by
    simp only [constr53, split_join]
    rw [if_pos hj]
  rw [e] at h
  obtain ⟨p, hp, he⟩ := Finset.mem_image.1 h
  rw [Finset.mem_product] at hp
  exact ⟨⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩, by unfold ICommit.cs; rw [← hx, he]⟩

theorem coins_dec_pos (s : (constr53 Ci Co J).Coins) (i : Fin Ci.ℓ) (j : Fin Co.ℓ) (hj : j.1 ≠ 0) :
    (constr53 Ci Co J).cs s (joinIdx i j) ∈ Co.R j := by
  obtain ⟨x, hx, h⟩ : ∃ x, x = (s (joinIdx i j)).1 ∧ x ∈ (constr53 Ci Co J).R (joinIdx i j) :=
    ⟨_, rfl, (s (joinIdx i j)).2⟩
  have e : (constr53 Ci Co J).R (joinIdx i j) = Co.R j := by
    simp only [constr53, split_join]
    rw [if_neg hj]
  rw [e] at h
  unfold ICommit.cs
  rw [← hx]
  exact h

theorem coins_split (hl : 0 < Co.ℓ) (s : (constr53 Ci Co J).Coins) :
    ∃ (r : Ci.Coins) (ρ : Fin Ci.ℓ → Co.Coins),
      (∀ i, (constr53 Ci Co J).cs s (joinIdx i ⟨0, hl⟩) = encList [(r i).1, (ρ i ⟨0, hl⟩).1]) ∧
      (∀ i j, j.1 ≠ 0 → (constr53 Ci Co J).cs s (joinIdx i j) = (ρ i j).1) := by
  classical
  have h0 : ∀ i : Fin Ci.ℓ, ∃ (r : ↥(Ci.R i)) (ρ : ↥(Co.R ⟨0, hl⟩)),
      (constr53 Ci Co J).cs s (joinIdx i ⟨0, hl⟩) = encList [r.1, ρ.1] :=
    fun i => coins_dec Ci Co J s i ⟨0, hl⟩ rfl
  choose r ρ0 h using h0
  have hz : ∀ j : Fin Co.ℓ, j.1 = 0 → j = ⟨0, hl⟩ := fun j hj => Fin.ext hj
  refine ⟨r, fun i j => if hj : j.1 = 0 then (hz j hj) ▸ ρ0 i
    else ⟨_, coins_dec_pos Ci Co J s i j hj⟩, fun i => ?_, fun i j hj => ?_⟩
  · simp only [dif_pos]
    exact h i
  · simp only [dif_neg hj]

/-- State of the recursive sender after `k` rounds. -/
noncomputable def inner (m : Str) (r : Ci.Coins) (i : Fin Ci.ℓ) : Str := Ci.tr m (Ci.cs r) i

theorem inner_state (m : Str) (r : Ci.Coins) (n : ℕ) (hn : n < Ci.ℓ) :
    (Ci.S ⟨n, hn⟩ (senderState Ci.init Ci.S m (Ci.cs r) n) (r ⟨n, hn⟩).1).2 =
      senderState Ci.init Ci.S m (Ci.cs r) (n + 1) := by
  simp only [senderState]
  rw [dif_pos hn]
  rfl

noncomputable def ostate (y : Str) (ρ : Co.Coins) (j : ℕ) : Co.σ := senderState Co.init Co.S y (Co.cs ρ) j

theorem ostate_succ (y : Str) (ρ : Co.Coins) (j : ℕ) (hj : j < Co.ℓ) :
    (Co.S ⟨j, hj⟩ (ostate Co y ρ j) (ρ ⟨j, hj⟩).1).2 = ostate Co y ρ (j + 1) := by
  unfold ostate
  simp only [senderState]
  rw [dif_pos hj]
  rfl

/-- Invariant of the recursive sender after `n * ℓ + q` rounds (`q ≤ ℓ`). -/
structure Inv (m : Str) (r : Ci.Coins) (ρ : Fin Ci.ℓ → Co.Coins) (n q : ℕ)
    (st : Ci.σ × (ℕ → Str) × (ℕ → Co.σ)) : Prop where
  s1 : st.1 = senderState Ci.init Ci.S m (Ci.cs r) (if q = 0 then n else n + 1)
  s2 : ∀ i : Fin Ci.ℓ, (i.1 < n ∨ (i.1 = n ∧ 0 < q)) → st.2.1 i.1 = inner Ci m r i
  s3 : ∀ i : Fin Ci.ℓ, i.1 < n → st.2.2 i.1 = ostate Co (inner Ci m r i) (ρ i) Co.ℓ
  s4 : ∀ i : Fin Ci.ℓ, i.1 = n → 0 < q → st.2.2 i.1 = ostate Co (inner Ci m r i) (ρ i) q

variable (m : Str) (hl : 0 < Co.ℓ) (s : (constr53 Ci Co J).Coins) (r : Ci.Coins)
  (ρ : Fin Ci.ℓ → Co.Coins)
  (h0 : ∀ i, (constr53 Ci Co J).cs s (joinIdx i ⟨0, hl⟩) = encList [(r i).1, (ρ i ⟨0, hl⟩).1])
  (h1 : ∀ i j, j.1 ≠ 0 → (constr53 Ci Co J).cs s (joinIdx i j) = (ρ i j).1)

noncomputable abbrev st53 (k : ℕ) : Ci.σ × (ℕ → Str) × (ℕ → Co.σ) :=
  senderState (constr53 Ci Co J).init (constr53 Ci Co J).S m ((constr53 Ci Co J).cs s) k

include h0 h1 in
/-- One round from `(n, q)` with `q < ℓ`: the next state and the message sent. -/
theorem round (n q : ℕ) (hn : n < Ci.ℓ) (hq : q < Co.ℓ)
    (hI : Inv Ci Co m r ρ n q (st53 Ci Co J m s (n * Co.ℓ + q))) :
    Inv Ci Co m r ρ n (q + 1) (st53 Ci Co J m s (n * Co.ℓ + q + 1)) ∧
      (constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s) (joinIdx ⟨n, hn⟩ ⟨q, hq⟩) =
        Co.tr (inner Ci m r ⟨n, hn⟩) (Co.cs (ρ ⟨n, hn⟩)) ⟨q, hq⟩ := by
  have hk : (joinIdx (⟨n, hn⟩ : Fin Ci.ℓ) (⟨q, hq⟩ : Fin Co.ℓ)).1 = n * Co.ℓ + q := by
    rw [join_val]; simp; ring
  have hlt : n * Co.ℓ + q < (constr53 Ci Co J).ℓ := by
    rw [← hk]; exact (joinIdx (⟨n, hn⟩ : Fin Ci.ℓ) (⟨q, hq⟩ : Fin Co.ℓ)).2
  have hfin : (⟨n * Co.ℓ + q, hlt⟩ : Fin (constr53 Ci Co J).ℓ) =
      joinIdx (⟨n, hn⟩ : Fin Ci.ℓ) (⟨q, hq⟩ : Fin Co.ℓ) := Fin.ext hk.symm
  have hstep : st53 Ci Co J m s (n * Co.ℓ + q + 1) =
      ((constr53 Ci Co J).S (joinIdx ⟨n, hn⟩ ⟨q, hq⟩) (st53 Ci Co J m s (n * Co.ℓ + q))
        ((constr53 Ci Co J).cs s (joinIdx ⟨n, hn⟩ ⟨q, hq⟩))).2 := by
    simp only [st53, senderState]
    rw [dif_pos hlt, hfin]
  have htr : (constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s) (joinIdx ⟨n, hn⟩ ⟨q, hq⟩) =
      ((constr53 Ci Co J).S (joinIdx ⟨n, hn⟩ ⟨q, hq⟩) (st53 Ci Co J m s (n * Co.ℓ + q))
        ((constr53 Ci Co J).cs s (joinIdx ⟨n, hn⟩ ⟨q, hq⟩))).1 := by
    unfold ICommit.tr transcript st53
    rw [hk]
    rfl
  rw [hstep, htr]
  generalize st53 Ci Co J m s (n * Co.ℓ + q) = st at hI ⊢
  by_cases hq0 : q = 0
  · subst hq0
    have e : (⟨0, hq⟩ : Fin Co.ℓ) = ⟨0, hl⟩ := rfl
    have hs1 : st.1 = senderState Ci.init Ci.S m (Ci.cs r) n := by simpa using hI.s1
    have hS : (constr53 Ci Co J).S (joinIdx ⟨n, hn⟩ ⟨0, hq⟩) st
          ((constr53 Ci Co J).cs s (joinIdx ⟨n, hn⟩ ⟨0, hq⟩)) =
        ((Co.S ⟨0, hq⟩ (Co.init (inner Ci m r ⟨n, hn⟩)) (ρ ⟨n, hn⟩ ⟨0, hq⟩).1).1,
          (senderState Ci.init Ci.S m (Ci.cs r) (n + 1),
            Function.update st.2.1 n (inner Ci m r ⟨n, hn⟩),
            Function.update st.2.2 n
              (Co.S ⟨0, hq⟩ (Co.init (inner Ci m r ⟨n, hn⟩)) (ρ ⟨n, hn⟩ ⟨0, hq⟩).1).2)) := by
      rw [e, h0 ⟨n, hn⟩]
      simp only [constr53, split_join]
      simp only [if_true]
      simp only [decList_encList, Option.getD_some, List.getD_cons_zero, List.getD_cons_succ]
      rw [hs1]
      have hy : (Ci.S ⟨n, hn⟩ (senderState Ci.init Ci.S m (Ci.cs r) n) (r ⟨n, hn⟩).1).1 =
          inner Ci m r ⟨n, hn⟩ := rfl
      rw [hy, inner_state Ci m r n hn]
    rw [hS]
    refine ⟨⟨by simp, ?_, ?_, ?_⟩, rfl⟩
    · intro i hi
      change Function.update st.2.1 n (inner Ci m r ⟨n, hn⟩) i.1 = _
      by_cases hin : i.1 = n
      · have : i = ⟨n, hn⟩ := Fin.ext hin
        subst this
        simp
      · rw [Function.update_of_ne hin]
        exact hI.s2 i (Or.inl (by omega))
    · intro i hi
      change Function.update st.2.2 n _ i.1 = _
      rw [Function.update_of_ne (by omega)]
      exact hI.s3 i hi
    · intro i hi _
      have : i = ⟨n, hn⟩ := Fin.ext hi
      subst this
      change Function.update st.2.2 n _ n = _
      rw [Function.update_self]
      exact ostate_succ Co _ (ρ ⟨n, hn⟩) 0 hq
  · have hs4 := hI.s4 ⟨n, hn⟩ rfl (Nat.pos_of_ne_zero hq0)
    have hS : (constr53 Ci Co J).S (joinIdx ⟨n, hn⟩ ⟨q, hq⟩) st
          ((constr53 Ci Co J).cs s (joinIdx ⟨n, hn⟩ ⟨q, hq⟩)) =
        ((Co.S ⟨q, hq⟩ (ostate Co (inner Ci m r ⟨n, hn⟩) (ρ ⟨n, hn⟩) q) (ρ ⟨n, hn⟩ ⟨q, hq⟩).1).1,
          (st.1, st.2.1, Function.update st.2.2 n
            (Co.S ⟨q, hq⟩ (ostate Co (inner Ci m r ⟨n, hn⟩) (ρ ⟨n, hn⟩) q)
              (ρ ⟨n, hn⟩ ⟨q, hq⟩).1).2)) := by
      rw [h1 ⟨n, hn⟩ ⟨q, hq⟩ hq0]
      simp only [constr53, split_join]
      rw [if_neg hq0]
      simp only [hs4]
    rw [hS]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · have := hI.s1
      rw [if_neg hq0] at this
      simpa using this
    · intro i hi
      exact hI.s2 i (by omega)
    · intro i hi
      change Function.update st.2.2 n _ i.1 = _
      rw [Function.update_of_ne (by omega)]
      exact hI.s3 i hi
    · intro i hi _
      have : i = ⟨n, hn⟩ := Fin.ext hi
      subst this
      change Function.update st.2.2 n _ n = _
      rw [Function.update_self]
      exact ostate_succ Co _ (ρ ⟨n, hn⟩) q hq

include hl h0 h1 in
theorem inv_all : ∀ n ≤ Ci.ℓ, Inv Ci Co m r ρ n 0 (st53 Ci Co J m s (n * Co.ℓ)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, fun i hi => by omega, fun i hi => by omega, fun i _ h => by omega⟩
    simp [st53, senderState, constr53]
  | succ n ih =>
    intro hn
    have hn' : n < Ci.ℓ := by omega
    have hq : ∀ q ≤ Co.ℓ, Inv Ci Co m r ρ n q (st53 Ci Co J m s (n * Co.ℓ + q)) := by
      intro q
      induction q with
      | zero => intro _; exact ih (by omega)
      | succ q ihq =>
        intro hq
        exact (round Ci Co J m hl s r ρ h0 h1 n q hn' (by omega) (ihq (by omega))).1
    have hf := hq Co.ℓ (le_refl _)
    rw [show (n + 1) * Co.ℓ = n * Co.ℓ + Co.ℓ by ring]
    have hne : Co.ℓ ≠ 0 := by omega
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i _ h => by omega⟩
    · have := hf.s1
      rw [if_neg hne] at this
      simpa using this
    · exact hf.s2 i (by omega)
    · by_cases h : i.1 = n
      · exact hf.s4 i h (by omega)
      · exact hf.s3 i (by omega)

include hl h0 h1 in
theorem transcript53 (i : Fin Ci.ℓ) (j : Fin Co.ℓ) :
    (constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s) (joinIdx i j) =
      Co.tr (inner Ci m r i) (Co.cs (ρ i)) j := by
  have hq : ∀ q ≤ Co.ℓ, Inv Ci Co m r ρ i.1 q (st53 Ci Co J m s (i.1 * Co.ℓ + q)) := by
    intro q
    induction q with
    | zero => intro _; exact inv_all Ci Co J m hl s r ρ h0 h1 i.1 (by omega)
    | succ q ihq =>
      intro hq
      exact (round Ci Co J m hl s r ρ h0 h1 i.1 q i.2 (by omega) (ihq (by omega))).1
  exact (round Ci Co J m hl s r ρ h0 h1 i.1 j.1 i.2 j.2 (hq j.1 (by omega))).2

include hl h0 h1 in
theorem final53 :
    let st := (constr53 Ci Co J).final m ((constr53 Ci Co J).cs s)
    Ci.final m (Ci.cs r) = st.1 ∧
    (∀ i : Fin Ci.ℓ, st.2.1 i.1 = inner Ci m r i) ∧
    (∀ i : Fin Ci.ℓ, st.2.2 i.1 = Co.final (inner Ci m r i) (Co.cs (ρ i))) := by
  have h := inv_all Ci Co J m hl s r ρ h0 h1 Ci.ℓ (le_refl _)
  refine ⟨?_, fun i => h.s2 i (Or.inl i.2), fun i => h.s3 i i.2⟩
  have := h.s1
  simp only [if_true] at this
  exact this.symm

end SuccinctArgOWF.Kilian.Dev.Comp

namespace SuccinctArgOWF.Kilian

open Dev.Comp

theorem chk_composition_theorem :
    ∃ C : ℕ, ∀ (Ci Co : ICommit) (J : ℕ → ℕ → ℕ × ℕ) (d s : ℕ),
      1 ≤ Ci.ℓ → 1 ≤ Co.ℓ → Co.N = d → Ci.LocalVer d J → Co.SenderBits s →
        (constr53 Ci Co J).ℓ = Ci.ℓ * Co.ℓ ∧
        (constr53 Ci Co J).SenderBits (Ci.ℓ * s) ∧
        (Ci.Complete → Co.Complete → (constr53 Ci Co J).Complete) ∧
        (∀ t V : ℕ, IsOverheadBound Ci Co J t V → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (constr53 Ci Co J).bindInt t ≤
            Ci.bindInt (tEps C Ci.ℓ t V d ε) + 2 * (Ci.ℓ : ℝ) * Co.bindInt (tEps C Ci.ℓ t V d ε) +
              ε) ∧
        (∀ (st : Ci.σ × (ℕ → Str) × (ℕ → Co.σ)) (a b : ℕ), (constr53 Ci Co J).Open st a b =
          encList [Ci.Open st.1 a b, encList ((List.range Ci.ℓ).flatMap fun i =>
            [sub (st.2.1 i) (J a b).1 (J a b).2, Co.Open (st.2.2 i) (J a b).1 (J a b).2])]) ∧
        (∀ (dout : ℕ) (Jout : ℕ → ℕ → ℕ × ℕ), Co.LocalVer dout Jout →
          (constr53 Ci Co J).LocalVer dout fun a b => Jout (J a b).1 (J a b).2) := by
  obtain ⟨C, hC⟩ := lemma_5_4
  refine ⟨C, ?_⟩
  intro Ci Co J d s hci hco hN hloc hbits
  have hl : 0 < Co.ℓ := hco
  have inner_len : ∀ (m : Str), m.length = Ci.N → ∀ (r : Ci.Coins) (i : Fin Ci.ℓ),
      (inner Ci m r i).length = Co.N := by
    intro m hm r i
    rw [hN]; exact hloc.1 m hm r i
  -- block decomposition of sums over the rounds
  have sum_blocks : ∀ f : Fin (Ci.ℓ * Co.ℓ) → ℕ,
      (∑ k, f k) = ∑ i : Fin Ci.ℓ, ∑ j : Fin Co.ℓ, f (joinIdx i j) := by
    intro f
    rw [← Fintype.sum_prod_type' (f := fun i j => f (joinIdx i j))]
    exact (Equiv.sum_comp finProdFinEquiv f).symm
  refine ⟨rfl, ?_, ?_, fun t V hV ε h1 h2 => hC Ci Co J d hci hco hN hloc t V hV ε h1 h2,
    fun st a b => rfl, ?_⟩
  · intro m hm s'
    have hm' : m.length = Ci.N := hm
    obtain ⟨r, ρ, h0, h1⟩ := coins_split Ci Co J hl s'
    rw [List.sum_ofFn]
    refine (sum_blocks _).trans ?_
    have : ∀ i : Fin Ci.ℓ, (∑ j : Fin Co.ℓ,
        ((constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s') (joinIdx i j)).length) = s := by
      intro i
      have := hbits (inner Ci m r i) (inner_len m hm' r i) (ρ i)
      rw [List.sum_ofFn] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by
        rw [transcript53 Ci Co J m hl s' r ρ h0 h1 i j]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  · intro hCi hCo m hm s' a b hab
    have hm' : m.length = Ci.N := hm
    have hab' : IsInterval Ci.N a b := hab
    obtain ⟨r, ρ, h0, h1⟩ := coins_split Ci Co J hl s'
    obtain ⟨hf1, hf2, hf3⟩ := final53 Ci Co J m hl s' r ρ h0 h1
    set st := (constr53 Ci Co J).final m ((constr53 Ci Co J).cs s') with hst
    have hJ := hloc.2.1 a b hab'
    set a' := (J a b).1 with ha'
    set b' := (J a b).2 with hb'
    have hsublen : ∀ y : Str, y.length = Co.N → (sub y a' b').length = b' + 1 - a' := by
      intro y hy
      obtain ⟨x1, x2, x3⟩ := hJ
      simp [sub, hy, hN]; omega
    set L : List Str := (List.range Ci.ℓ).flatMap fun i =>
      [sub (st.2.1 i) a' b', Co.Open (st.2.2 i) a' b'] with hL
    have hπ : (constr53 Ci Co J).Open st a b = encList [Ci.Open st.1 a b, encList L] := rfl
    have hop : openParts (encList [Ci.Open st.1 a b, encList L]) = (Ci.Open st.1 a b, L) := by
      unfold openParts
      simp [decList_encList]
    have hLlen : ∀ n, (((List.range n).flatMap fun i =>
        [sub (st.2.1 i) a' b', Co.Open (st.2.2 i) a' b'] : List Str)).length = 2 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    have hLget : ∀ n i, i < n →
        (((List.range n).flatMap fun i =>
          [sub (st.2.1 i) a' b', Co.Open (st.2.2 i) a' b'] : List Str)).getD (2 * i) [] =
          sub (st.2.1 i) a' b' ∧
        (((List.range n).flatMap fun i =>
          [sub (st.2.1 i) a' b', Co.Open (st.2.2 i) a' b'] : List Str)).getD (2 * i + 1) [] =
          Co.Open (st.2.2 i) a' b' := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        rw [List.range_succ, List.flatMap_append]
        by_cases hin : i < n
        · obtain ⟨u, v⟩ := ih i hin
          simp only [List.getD_eq_getElem?_getD] at u v ⊢
          rw [List.getElem?_append_left (by rw [hLlen]; omega),
            List.getElem?_append_left (by rw [hLlen]; omega)]
          exact ⟨u, v⟩
        · have : i = n := by omega
          subst this
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [hLlen]),
            List.getElem?_append_right (by rw [hLlen]; omega)]
          simp [hLlen]
    have hu : ∀ i : Fin Ci.ℓ, L.getD (2 * i.1) [] = sub (inner Ci m r i) a' b' := by
      intro i
      rw [hL, (hLget Ci.ℓ i.1 i.2).1, hf2 i]
    have hσ : ∀ i : Fin Ci.ℓ, L.getD (2 * i.1 + 1) [] =
        Co.Open (Co.final (inner Ci m r i) (Co.cs (ρ i))) a' b' := by
      intro i
      rw [hL, (hLget Ci.ℓ i.1 i.2).2, hf3 i]
    have hfp : ∀ i : Fin Ci.ℓ, firstPair Ci.ℓ Co.ℓ ((constr53 Ci Co J).cs s') i =
        [(r i).1, (ρ i ⟨0, hl⟩).1] := by
      intro i
      unfold firstPair
      rw [dif_pos hl, h0 i, decList_encList]
      rfl
    have hr : (fun i : Fin Ci.ℓ => (firstPair Ci.ℓ Co.ℓ ((constr53 Ci Co J).cs s') i).getD 0 []) =
        Ci.cs r := by
      funext i; rw [hfp]; rfl
    have hρ : ∀ i : Fin Ci.ℓ, (fun j : Fin Co.ℓ =>
        if j.1 = 0 then (firstPair Ci.ℓ Co.ℓ ((constr53 Ci Co J).cs s') i).getD 1 []
        else (constr53 Ci Co J).cs s' (joinIdx i j)) = Co.cs (ρ i) := by
      intro i
      funext j
      by_cases hj : j.1 = 0
      · have : j = ⟨0, hl⟩ := Fin.ext hj
        subst this
        rw [if_pos rfl, hfp]; rfl
      · rw [if_neg hj, h1 i j hj]; rfl
    rw [hπ]
    change decide _ = true
    rw [decide_eq_true_eq]
    simp only [hop, ← ha', ← hb']
    refine ⟨by rw [decList_encList]; rfl, hLlen _, fun i => ?_, ?_⟩
    · rw [hu i, hσ i]
      refine ⟨hsublen _ (inner_len m hm' r i), ?_⟩
      rw [hρ i]
      have htr : (fun j => (constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s') (joinIdx i j)) =
          Co.tr (inner Ci m r i) (Co.cs (ρ i)) :=
        funext fun j => transcript53 Ci Co J m hl s' r ρ h0 h1 i j
      rw [htr]
      exact hCo (inner Ci m r i) (inner_len m hm' r i) (ρ i) a' b' (hN ▸ hJ)
    · rw [hr]
      have hcomp := hCi m hm' r a b hab'
      have hfin : Ci.Open (Ci.final m (Ci.cs r)) a b = Ci.Open st.1 a b := by rw [hf1]
      rw [hfin] at hcomp
      rw [← hcomp]
      have hemb : ∀ i : Fin Ci.ℓ, (embed Co.N a' b' (L.getD (2 * i.1) [])).length = d ∧
          sub (embed Co.N a' b' (L.getD (2 * i.1) [])) a' b' = sub (inner Ci m r i) a' b' := by
        intro i
        have hy := inner_len m hm' r i
        have hlen := hsublen _ hy
        obtain ⟨x1, x2, x3⟩ := hJ
        rw [hu i]
        constructor
        · unfold embed
          simp only [List.length_append, List.length_replicate, hlen]
          omega
        · change ((List.replicate (a' - 1) false ++ sub (inner Ci m r i) a' b' ++
              List.replicate (Co.N - b') false).drop (a' - 1)).take (b' + 1 - a') = _
          rw [List.append_assoc, List.drop_left' (by simp), List.take_left' hlen]
      exact hloc.2.2 r (fun i => embed Co.N a' b' (L.getD (2 * i.1) [])) (Ci.tr m (Ci.cs r)) a b
        _ _ hab' (fun i => (hemb i).1) (fun i => hloc.1 m hm' r i) (fun i => (hemb i).2)
  · intro dout Jout hout
    refine ⟨?_, ?_, ?_⟩
    · intro m hm s' k
      have hm' : m.length = Ci.N := hm
      obtain ⟨r, ρ, h0, h1⟩ := coins_split Ci Co J hl s'
      have e := transcript53 Ci Co J m hl s' r ρ h0 h1 (splitIdx (c := Ci.ℓ) (ℓ := Co.ℓ) k).1
        (splitIdx k).2
      have e' := (congrArg ((constr53 Ci Co J).tr m ((constr53 Ci Co J).cs s'))
        (join_split Ci Co k)).symm.trans e
      rw [e']
      exact hout.1 _ (inner_len m hm' r _) _ _
    · intro a b hab
      have hab' : IsInterval Ci.N a b := hab
      have := hloc.2.1 a b hab'
      exact hout.2.1 _ _ (hN ▸ this)
    · intro s' τ τ' a b v π hab hτ hτ' heq
      have hab' : IsInterval Ci.N a b := hab
      obtain ⟨r, ρ, h0, h1⟩ := coins_split Ci Co J hl s'
      have hJ : IsInterval Co.N (J a b).1 (J a b).2 := hN ▸ hloc.2.1 a b hab'
      have hρ : ∀ i : Fin Ci.ℓ, (fun j : Fin Co.ℓ =>
          if j.1 = 0 then (firstPair Ci.ℓ Co.ℓ ((constr53 Ci Co J).cs s') i).getD 1 []
          else (constr53 Ci Co J).cs s' (joinIdx i j)) = Co.cs (ρ i) := by
        intro i
        funext j
        by_cases hj : j.1 = 0
        · have : j = ⟨0, hl⟩ := Fin.ext hj
          subst this
          rw [if_pos rfl]
          unfold firstPair
          rw [dif_pos hl, h0 i, decList_encList]; rfl
        · rw [if_neg hj, h1 i j hj]; rfl
      have key : ∀ (i : Fin Ci.ℓ) (u σ : Str),
          Co.Ver (Co.cs (ρ i)) (fun j => τ (joinIdx i j)) (J a b).1 (J a b).2 u σ =
          Co.Ver (Co.cs (ρ i)) (fun j => τ' (joinIdx i j)) (J a b).1 (J a b).2 u σ :=
        fun i u σ => hout.2.2 (ρ i) _ _ _ _ u σ hJ (fun j => hτ _) (fun j => hτ' _)
          (fun j => heq _)
      change decide _ = decide _
      apply decide_eq_decide.2
      simp only [hρ, key]

end SuccinctArgOWF.Kilian
end

theorem solution : type_of% @SuccinctArgOWF.Kilian.chk_composition_theorem := @SuccinctArgOWF.Kilian.chk_composition_theorem
