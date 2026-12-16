-- Prove2me | solution 1 for Prove2MeTwoKTwoPathPerfect.counterfamily
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T22:37:07.361487+00:00
-- url     : https://prove2.me/submissions/aab0b1ce-c8e3-4b01-9635-66bc4c7040d7

import Definitions.hex_a8.hex_28.Def_Prove2MeTwoKTwoPathPerfect
import Mathlib

namespace TKTSol

open Prove2MeTwoKTwoPathPerfect SimpleGraph

variable (m : ℕ)

/-- Vertices: the clique `A` (indexed by groups), the clique `B` (groups of size two),
and one vertex per transversal of the groups. -/
abbrev V := Fin m ⊕ (Fin m × Bool) ⊕ (Fin m → Bool)

def adjR : V m → V m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr (.inl (j, _)) => i ≠ j
  | .inl _, .inr (.inr _) => True
  | .inr (.inl (j, _)), .inl i => i ≠ j
  | .inr (.inl b), .inr (.inl b') => b ≠ b'
  | .inr (.inl (i, s)), .inr (.inr T) => T i ≠ s
  | .inr (.inr _), .inl _ => True
  | .inr (.inr T), .inr (.inl (i, s)) => T i ≠ s
  | .inr (.inr _), .inr (.inr _) => False

def G0 : SimpleGraph (V m) where
  Adj := adjR m
  symm := ⟨fun u v h => by
    rcases u with i | (⟨i, s⟩ | T) <;> rcases v with j | (⟨j, t⟩ | U) <;>
      simp only [adjR] at h ⊢ <;> first | exact h.symm | exact h | trivial⟩
  loopless := ⟨fun u h => by
    rcases u with i | (⟨i, s⟩ | T) <;> simp [adjR] at h⟩

/-- Encoding of `B` into `{0, …, 2m-1}`. -/
def enc {m : ℕ} (i : Fin m) (s : Bool) : ℕ := 2 * i.val + s.toNat

theorem enc_lt {m : ℕ} (i : Fin m) (s : Bool) : enc i s < 2 * m := by
  unfold enc; have := i.2; have := Bool.toNat_le s; omega

theorem enc_inj {m : ℕ} {i j : Fin m} {s t : Bool} (h : enc i s = enc j t) : i = j ∧ s = t := by
  unfold enc at h
  have hs := Bool.toNat_le s
  have ht := Bool.toNat_le t
  have hij : i.val = j.val := by omega
  refine ⟨Fin.ext hij, ?_⟩
  have : s.toNat = t.toNat := by omega
  cases s <;> cases t <;> simp_all

open Classical in
/-- The coloring that sends every vertex except `x_T` below `2m`. -/
noncomputable def col {m : ℕ} (T : Fin m → Bool) : V m → ℕ
  | .inl j => enc j (T j)
  | .inr (.inl (i, s)) => enc i s
  | .inr (.inr U) => if h : ∃ i, U i ≠ T i then enc h.choose (U h.choose) else 2 * m

theorem col_valid {m : ℕ} (T : Fin m → Bool) (u v : V m) (h : (G0 m).Adj u v) :
    col T u ≠ col T v := by
  have key : ∀ (U : Fin m → Bool) (h : ∃ i, U i ≠ T i), U h.choose ≠ T h.choose := fun U h =>
    h.choose_spec
  intro heq
  rcases u with i | (⟨i, s⟩ | U) <;> rcases v with j | (⟨j, t⟩ | W) <;>
    simp only [G0, adjR, col] at h heq
  · exact h (enc_inj heq).1
  · exact h (enc_inj heq).1
  · split_ifs at heq with hW
    · obtain ⟨h1, h2⟩ := enc_inj heq
      exact key W hW (by rw [← h1] at h2 ⊢; exact h2.symm)
    · have := enc_lt i (T i); omega
  · exact h (enc_inj heq).1.symm
  · obtain ⟨h1, h2⟩ := enc_inj heq; exact h (by rw [h1, h2])
  · split_ifs at heq with hW
    · obtain ⟨h1, h2⟩ := enc_inj heq
      subst h1; exact h h2.symm
    · have := enc_lt i s; omega
  · split_ifs at heq with hU
    · obtain ⟨h1, h2⟩ := enc_inj heq
      exact key U hU (by rw [h1] at h2 ⊢; exact h2)
    · have := enc_lt j (T j); omega
  · split_ifs at heq with hU
    · obtain ⟨h1, h2⟩ := enc_inj heq
      subst h1; exact h h2
    · have := enc_lt j t; omega

theorem col_lt {m : ℕ} (T : Fin m → Bool) (v : V m) (hv : v ≠ .inr (.inr T)) :
    col T v < 2 * m := by
  rcases v with i | (⟨i, s⟩ | U) <;> simp only [col]
  · exact enc_lt _ _
  · exact enc_lt _ _
  · split_ifs with hU
    · exact enc_lt _ _
    · exfalso; apply hv; congr 2; funext i; by_contra hne; exact hU ⟨i, hne⟩

theorem col_le {m : ℕ} (T : Fin m → Bool) (v : V m) : col T v < 2 * m + 1 := by
  by_cases hv : v = .inr (.inr T)
  · subst hv; simp [col]
  · have := col_lt T v hv; omega

theorem colorable_succ : (G0 m).Colorable (2 * m + 1) :=
  ⟨Coloring.mk (fun v => ⟨col (fun _ => false) v, col_le _ v⟩) fun {u v} h heq =>
    col_valid _ u v h (congrArg Fin.val heq)⟩

theorem not_colorable : ¬ (G0 m).Colorable (2 * m) := by
  rintro ⟨c⟩
  set f : Fin m × Bool → Fin (2 * m) := fun b => c (.inr (.inl b)) with hf
  have finj : Function.Injective f := by
    intro b b' h
    by_contra hne
    exact c.valid (show (G0 m).Adj (.inr (.inl b)) (.inr (.inl b')) from hne) h
  have fbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, by simp [mul_comm]⟩
  set g := Function.surjInv fbij.2 with hg
  have hfg : ∀ y, f (g y) = y := Function.surjInv_eq fbij.2
  have hgA : ∀ j : Fin m, (g (c (.inl j))).1 = j := by
    intro j
    by_contra hne
    have hadj : (G0 m).Adj (.inl j) (.inr (.inl (g (c (.inl j))))) := by
      show adjR m (.inl j) (.inr (.inl ((g (c (.inl j))).1, (g (c (.inl j))).2)))
      exact fun h => hne h.symm
    exact c.valid hadj (hfg (c (.inl j))).symm
  set T : Fin m → Bool := fun j => (g (c (.inl j))).2 with hT
  obtain ⟨⟨i, s⟩, hb⟩ := fbij.2 (c (.inr (.inr T)))
  by_cases hs : T i = s
  · have e1 : g (c (.inl i)) = (i, s) := by
      rw [← hs]; exact Prod.ext (hgA i) rfl
    have e2 : c (.inl i) = c (.inr (.inr T)) := by
      rw [← hb, ← e1]; exact (hfg _).symm
    exact c.valid (show (G0 m).Adj (.inl i) (.inr (.inr T)) from trivial) e2
  · exact c.valid (show (G0 m).Adj (.inr (.inl (i, s))) (.inr (.inr T)) from hs) hb

theorem chrom : (G0 m).chromaticNumber = (2 * m + 1 : ℕ) := by
  apply le_antisymm (colorable_succ m).chromaticNumber_le
  rw [le_chromaticNumber_iff_colorable]
  intro k hk
  by_contra hlt
  push Not at hlt
  exact not_colorable m (hk.mono (by omega))

/-! ### Chain counting -/

theorem chain_count {α : Type*} (R : α → α → Prop) (P : α → Bool)
    (hP : ∀ a b, R a b → ¬ (P a = true ∧ P b = true)) :
    ∀ l : List α, l.IsChain R →
      l.countP P ≤ l.countP (fun a => !P a) + 1 ∧
      ∀ a, l.head? = some a → P a = false → l.countP P ≤ l.countP (fun a => !P a) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hc
    have ht : t.IsChain R := hc.tail
    obtain ⟨ih1, ih2⟩ := ih ht
    cases hPa : P a
    · simp only [List.countP_cons, hPa, Bool.not_false, if_true]
      simp only [Bool.false_eq_true, if_false, add_zero]
      refine ⟨by omega, fun _ _ _ => by omega⟩
    · simp only [List.countP_cons, hPa, Bool.not_true, if_true]
      simp only [Bool.false_eq_true, if_false, add_zero]
      refine ⟨?_, fun b hb hPb => ?_⟩
      · cases t with
        | nil => simp
        | cons b t' =>
          have hab : R a b := (List.isChain_cons_cons.1 hc).1
          have hPb : P b = false := by
            cases hb' : P b
            · rfl
            · exact absurd ⟨hPa, hb'⟩ (hP a b hab)
          have := ih2 b rfl hPb
          omega
      · simp at hb; subst hb; simp [hPa] at hPb

/-! ### Transfer to `Fin n` -/

noncomputable def e : V m ≃ Fin (Fintype.card (V m)) := Fintype.equivFin (V m)

noncomputable def G : SimpleGraph (Fin (Fintype.card (V m))) := (G0 m).comap (e m).symm

theorem G_adj (u v : Fin (Fintype.card (V m))) :
    (G m).Adj u v ↔ (G0 m).Adj ((e m).symm u) ((e m).symm v) := Iff.rfl

theorem chrom_G : (G m).chromaticNumber = (2 * m + 1 : ℕ) := by
  rw [← chrom m]
  apply le_antisymm
  · exact chromaticNumber_mono_of_hom ⟨(e m).symm, fun h => h⟩
  · refine chromaticNumber_mono_of_hom ⟨e m, fun {u v} h => ?_⟩
    rw [G_adj]; simpa using h

def isX {m : ℕ} : V m → Bool
  | .inr (.inr _) => true
  | _ => false

theorem pow_big (k : ℕ) : 3 * (k + 4) + 1 < 2 ^ (k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [show k + 1 + 4 = k + 4 + 1 by ring, pow_succ]; omega

theorem card_V : Fintype.card (V m) = m + (m * 2 + 2 ^ m) := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun]

theorem path_misses (hm : 3 * m + 1 < 2 ^ m) {u v : Fin (Fintype.card (V m))}
    (p : (G m).Walk u v) (hp : p.IsPath) : ∃ T, (e m) (.inr (.inr T)) ∉ p.support := by
  by_contra hall
  push Not at hall
  set P : Fin (Fintype.card (V m)) → Bool := fun w => isX ((e m).symm w) with hPdef
  have hP : ∀ a b, (G m).Adj a b → ¬ (P a = true ∧ P b = true) := by
    intro a b hab
    rw [G_adj] at hab
    simp only [hPdef]
    generalize (e m).symm a = x at hab ⊢
    generalize (e m).symm b = y at hab ⊢
    rcases x with i | (⟨i, s⟩ | T) <;> rcases y with j | (⟨j, t⟩ | U) <;>
      simp_all [isX, G0, adjR]
  have hc := (chain_count (G m).Adj P hP p.support p.isChain_adj_support).1
  have hnd : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length ≤ Fintype.card (V m) := by
    simpa using hnd.length_le_card
  have hsplit := List.length_eq_countP_add_countP P (l := p.support)
  have hX : 2 ^ m ≤ p.support.countP P := by
    rw [List.countP_eq_length_filter]
    have hsub : (Finset.univ.image fun T : Fin m → Bool => (e m) (.inr (.inr T))) ⊆
        (p.support.filter P).toFinset := by
      intro w hw
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hw
      simp only [List.mem_toFinset, List.mem_filter]
      exact ⟨hall T, by simp [hPdef, isX]⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at h1
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1.trans (List.toFinset_card_le _)
  have hlen' : p.support.length ≤ m + (m * 2 + 2 ^ m) := le_of_le_of_eq hlen (card_V m)
  have hneg : p.support.countP (fun a => !P a) =
      p.support.countP (fun a => decide ¬ P a = true) := by
    congr 1; funext a; simp
  rw [← hneg] at hsplit
  omega

theorem induce_colorable (hm : 3 * m + 1 < 2 ^ m) {u v : Fin (Fintype.card (V m))}
    {inst : DecidableEq (Fin (Fintype.card (V m)))}
    (p : (G m).Walk u v) (hp : p.IsPath) :
    ((G m).induce (@List.toFinset _ inst p.support : Set _)).chromaticNumber ≤
      (2 * m : ℕ) := by
  obtain ⟨T, hT⟩ := path_misses m hm p hp
  apply Colorable.chromaticNumber_le
  refine ⟨Coloring.mk (fun w => ⟨col T ((e m).symm w.1), col_lt T _ ?_⟩) ?_⟩
  · intro h
    apply hT
    have hw := w.2
    simp only [Finset.mem_coe, List.mem_toFinset] at hw
    rw [← h, Equiv.apply_symm_apply]
    exact hw
  · intro a b hab heq
    exact col_valid T _ _ hab (congrArg Fin.val heq)

theorem pathSpan_eq (hm : 3 * m + 1 < 2 ^ m) : pathSpan (G m) = (2 * m : ℕ) := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hm
    · exact h
  unfold pathSpan
  apply le_antisymm
  · apply sSup_le
    rintro q ⟨u, v, p, hp, rfl⟩
    exact induce_colorable m hm p hp
  · set l : List (Fin (Fintype.card (V m))) :=
      (Finset.univ : Finset (Fin m × Bool)).toList.map fun b => (e m) (.inr (.inl b)) with hl
    have hnd : l.Nodup := by
      rw [hl]
      exact (Finset.nodup_toList _).map (fun a b h => by simpa using h)
    have hne : l ≠ [] := by
      rw [hl]
      have : Nonempty (Fin m × Bool) := ⟨(⟨0, hm0⟩, false)⟩
      simpa using Finset.univ_nonempty.ne_empty
    have hpw : l.Pairwise (G m).Adj := by
      apply hnd.pairwise_of_forall_ne
      intro a ha b hb hab
      rw [hl, List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      rw [G_adj]
      simp only [Equiv.symm_apply_apply]
      show x ≠ y
      rintro rfl; exact hab rfl
    set p := Walk.ofSupport l hne hpw.isChain
    have hsupp : p.support = l := Walk.support_ofSupport hne hpw.isChain
    have hp : p.IsPath := by rw [Walk.isPath_def, hsupp]; exact hnd
    refine le_sSup_of_le (Set.mem_setOf_eq.mpr ⟨_, _, p, hp, rfl⟩) ?_
    refine le_chromaticNumber_of_pairwise_adj (ι := Fin m × Bool) (by simp [mul_comm])
      (fun b => ⟨(e m) (.inr (.inl b)), ?_⟩) ?_
    · simp only [Finset.mem_coe, List.mem_toFinset, hsupp, hl, List.mem_map]
      exact ⟨b, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · intro a b hab
      show (G0 m).Adj ((e m).symm ((e m) (.inr (.inl a)))) ((e m).symm ((e m) (.inr (.inl b))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hab

theorem no_twoEdges : ¬ Induces (G m) twoEdges := by
  rintro ⟨f, hf⟩
  set w : Fin 4 → V m := fun i => (e m).symm (f i) with hw
  have hadj : ∀ i j, (G0 m).Adj (w i) (w j) ↔ twoEdges i j := fun i j => hf i j
  have winj : Function.Injective w := (e m).symm.injective.comp f.injective
  have h01 := (hadj 0 1).2 (by simp [twoEdges])
  have h23 := (hadj 2 3).2 (by simp [twoEdges])
  have n02 : ¬ (G0 m).Adj (w 0) (w 2) := fun h => by simpa [twoEdges] using (hadj 0 2).1 h
  have n03 : ¬ (G0 m).Adj (w 0) (w 3) := fun h => by simpa [twoEdges] using (hadj 0 3).1 h
  have n12 : ¬ (G0 m).Adj (w 1) (w 2) := fun h => by simpa [twoEdges] using (hadj 1 2).1 h
  have n13 : ¬ (G0 m).Adj (w 1) (w 3) := fun h => by simpa [twoEdges] using (hadj 1 3).1 h
  have d02 : w 0 ≠ w 2 := fun h => by simpa using winj h
  have d03 : w 0 ≠ w 3 := fun h => by simpa using winj h
  have d12 : w 1 ≠ w 2 := fun h => by simpa using winj h
  have d13 : w 1 ≠ w 3 := fun h => by simpa using winj h
  clear_value w
  clear hadj winj hf
  revert h01 h23 n02 n03 n12 n13 d02 d03 d12 d13
  rcases w 0 with a0 | (⟨a0, s0⟩ | T0) <;> rcases w 1 with a1 | (⟨a1, s1⟩ | T1) <;>
    rcases w 2 with a2 | (⟨a2, s2⟩ | T2) <;> rcases w 3 with a3 | (⟨a3, s3⟩ | T3) <;>
    simp only [G0, adjR] <;> intros <;> grind

theorem fivePath_twoEdges {W : Type} (H : SimpleGraph W) (h : Induces H fivePath) :
    Induces H twoEdges := by
  obtain ⟨f, hf⟩ := h
  let g : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  have ginj : Function.Injective g := by decide
  refine ⟨⟨fun i => f (g i), f.injective.comp ginj⟩, fun i j => ?_⟩
  simp only [Function.Embedding.coeFn_mk]
  rw [hf]
  revert i j
  unfold fivePath twoEdges
  decide

end TKTSol

open Prove2MeTwoKTwoPathPerfect in
theorem solution (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      (¬ Induces G twoEdges) ∧ (¬ Induces G fivePath) ∧
        G.chromaticNumber = pathSpan G + 1 := by
  have hm := TKTSol.pow_big N
  refine ⟨Fintype.card (TKTSol.V (N + 4)), ?_, TKTSol.G (N + 4), TKTSol.no_twoEdges (N + 4),
    fun h => TKTSol.no_twoEdges (N + 4) (TKTSol.fivePath_twoEdges _ h), ?_⟩
  · rw [TKTSol.card_V]
    exact (show N ≤ N + 4 by omega).trans (Nat.le_add_right _ _)
  · rw [TKTSol.chrom_G, TKTSol.pathSpan_eq _ hm]
    push_cast; rfl
