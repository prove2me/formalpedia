-- Prove2me | Definitions.hex_6a.hex_b8.Def_SPGT_EPLib2
-- name    : SPGT_EPLib2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:26.577378+00:00
-- url     : https://prove2.me/theorems/6ab81005-d34b-5a49-ba89-f01163658daf
-- title:
--   Even pairs §3 library, part 2 (3.5 and the induction)
-- statement:
--   Library chunk for the formalization of Section 3 of Chudnovsky–Seymour, *Even pairs in Berge graphs* (JCTB 2009): every graph $G$ such that neither $G$ nor $\overline{G}$ contains a long prism, a double diamond, or an odd wheel (in the sense of CRST, hypothesis $F_7$) admits a star cutset, an even pair, a dominant pair, or is complete.
--
--   The chunks of this chain (namespace `SPGT.EP`) contain, in order: list/hole utilities and the long-prism constructions from three paths; heredity of the $F_7$ hypotheses under induced subgraphs; the setting of Section 3 (a maximal anticonnected set $T$ with $N(T)$ not a clique, statements 3.1–3.3); the case of an odd outer path (statement 3.4); the case where all outer paths are even (statement 3.5); and the induction on $|V(G)|$ that assembles the main theorem.
--
--   CRST 15.7 (a hole and an antihole of length at least 5 in a graph satisfying $F_6$ share at most two vertices) is not imported here; it enters as an explicit hypothesis `K157`, so that the chain only depends on proved platform results (CRST 17.1, 17.2 and the Roussel–Rubio library).
--
--   **Formalization Note** These chunks contain auxiliary lemmas only; the final statement `SPGT.EP.impoverished` takes `K157` as an argument.
-- source:
--   Chudnovsky–Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009), Section 3 (statements 3.1–3.5 and the proof of 1.4); https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf

import Definitions.hex_a5.hex_28.Def_SPGT_EPLib1
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
def A5 (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) (v : V) : Prop :=
  XC G T v ∧ G.Adj v (R 1) ∧ ∀ i, 2 ≤ i → i < L → ¬ G.Adj v (R i)
def B5 (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) (v : V) : Prop :=
  XC G T v ∧ G.Adj v (R (L - 1)) ∧ ∀ i, 1 ≤ i → i + 1 < L → ¬ G.Adj v (R i)
structure S35 (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) : Prop where
  h : Ctx G T
  hev : ∀ p n, Outer G T p n → Even n
  hR : Outer G T R L
  hmin : ∀ p n, Outer G T p n → L ≤ n
theorem odd_segment (h : Ctx G T) (hev : ∀ p n, Outer G T p n → Even n) {p : ℕ → V} {m : ℕ}
    (hp : IP G p m) (hT : ∀ t, t ≤ m → p t ∉ T) (hm : XC G T (p m)) :
    ∀ n s, m - s = n → s ≤ m → XC G T (p s) → Odd (m - s) →
      ∃ i j, s ≤ i ∧ i < j ∧ j ≤ m ∧ Odd (j - i) ∧ (∀ t, i ≤ t → t ≤ j → XC G T (p t)) ∧
        (i = s ∨ ¬ XC G T (p (i - 1))) ∧ (j = m ∨ ¬ XC G T (p (j + 1))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hsm hs hodd
    obtain ⟨j0, hj0s, hj0m, hj0, hj0max⟩ := exists_max
      (P := fun j => ∀ t, s ≤ t → t ≤ j → XC G T (p t)) (i := s) (j := m)
      ⟨s, le_rfl, hsm, fun t h1 h2 => by rw [show t = s by omega]; exact hs⟩
    by_cases hj0e : j0 = m
    · subst hj0e
      obtain ⟨r, hr⟩ := hodd
      exact ⟨s, j0, le_rfl, by omega, le_rfl, ⟨r, hr⟩, hj0, Or.inl rfl, Or.inl rfl⟩
    have hnx : ¬ XC G T (p (j0 + 1)) := by
      intro hx
      apply hj0max (j0 + 1) (by omega) (by omega)
      intro t h1 h2
      by_cases ht : t = j0 + 1
      · rw [ht]; exact hx
      · exact hj0 t h1 (by omega)
    by_cases hoj : Odd (j0 - s)
    · obtain ⟨r, hr⟩ := hoj
      exact ⟨s, j0, le_rfl, by omega, hj0m, ⟨r, hr⟩, hj0, Or.inl rfl, Or.inr hnx⟩
    · rw [Nat.not_odd_iff_even] at hoj
      obtain ⟨e, he1, hem, he, hemin⟩ := exists_min (P := fun t => XC G T (p t)) (i := j0 + 1)
        (j := m) ⟨m, by omega, le_rfl, hm⟩
      have he2 : j0 + 2 ≤ e := by
        by_contra hlt
        have : e = j0 + 1 := by omega
        exact hnx (this ▸ he)
      have hO : Outer G T (fun t => p (j0 + t)) (e - j0) := by
        refine ⟨hp.sub j0 e (by omega) hem, by omega, by simpa using hj0 j0 hj0s le_rfl,
          by show XC G T (p (j0 + (e - j0))); rw [show j0 + (e - j0) = e by omega]; exact he, fun t h1 h2 => ?_⟩
        exact ⟨hT _ (by omega), hemin (j0 + t) (by omega) (by omega)⟩
      have hEe := hev _ _ hO
      have hodd' : Odd (m - e) := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hoj
        obtain ⟨c, hc⟩ := hEe
        exact ⟨a - b - c, by omega⟩
      obtain ⟨i, j, a1, a2, a3, a4, a5, a6, a7⟩ :=
        ih (m - e) (by omega) e rfl hem he hodd'
      refine ⟨i, j, by omega, a2, a3, a4, a5, Or.inr ?_, a7⟩
      rcases a6 with a6 | a6
      · subst a6
        exact hemin (i - 1) (by omega) (by omega)
      · exact a6
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem ip : IP G R L := s.hR.1
theorem R0 : XC G T (R 0) := s.hR.2.2.1
theorem RL : XC G T (R L) := s.hR.2.2.2.1
theorem int (i : ℕ) (h1 : 0 < i) (h2 : i < L) : R i ∉ T ∧ ¬ XC G T (R i) := s.hR.2.2.2.2 i h1 h2
theorem L4 : 4 ≤ L := by
  have h3 := s.h.outer3 s.hR
  obtain ⟨r, hr⟩ := s.hev _ _ s.hR
  omega
theorem adjR {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) : G.Adj (R i) (R j) ↔ (i + 1 = j ∨ j + 1 = i) :=
  s.ip.adj i j hi hj
theorem injR {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (e : R i = R j) : i = j := s.ip.inj i j hi hj e
theorem ne_int {v : V} (hv : XC G T v) {i : ℕ} (h1 : 0 < i) (h2 : i < L) : v ≠ R i :=
  fun e => (s.int i h1 h2).2 (e ▸ hv)
theorem rev : S35 G T (fun t => R (L - t)) L :=
  ⟨s.h, s.hev, s.hR.rev, s.hmin⟩
theorem revA (v : V) : A5 G T (fun t => R (L - t)) L v ↔ B5 G T R L v := by
  have hL := s.L4
  unfold A5 B5
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, fun i hi1 hi2 => ?_⟩
    have := h2 (L - i) (by omega) (by omega)
    dsimp only at this
    rwa [Nat.sub_sub_self (by omega)] at this
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, h1, fun i hi1 hi2 => h2 (L - i) (by omega) (by omega)⟩
theorem revB (v : V) : B5 G T (fun t => R (L - t)) L v ↔ A5 G T R L v := by
  have hL := s.L4
  unfold A5 B5
  have e1 : L - (L - 1) = 1 := by omega
  dsimp only
  simp only [e1]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, h1, fun i hi1 hi2 => ?_⟩
    have := h2 (L - i) (by omega) (by omega)
    rwa [Nat.sub_sub_self (by omega)] at this
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, h1, fun i hi1 hi2 => h2 (L - i) (by omega) (by omega)⟩
theorem A0 : A5 G T R L (R 0) := by
  have hL := s.L4
  refine ⟨s.R0, (s.adjR (by omega) (by omega)).mpr (by omega), fun i h1 h2 hh => ?_⟩
  have := (s.adjR (by omega) (by omega)).mp hh; omega
theorem BL : B5 G T R L (R L) := by
  have hL := s.L4
  refine ⟨s.RL, (s.adjR (by omega) (by omega)).mpr (by omega), fun i h1 h2 hh => ?_⟩
  have := (s.adjR (by omega) (by omega)).mp hh; omega
theorem Acl {a a' : V} (ha : A5 G T R L a) (ha' : A5 G T R L a') (hne : a ≠ a') : G.Adj a a' := by
  have hL := s.L4
  exact s.h.cl (R 1) (s.int 1 (by omega) (by omega)).1 (s.int 1 (by omega) (by omega)).2 a a'
    ha.1 ha'.1 ha.2.1.symm ha'.2.1.symm hne
theorem Bcl {b b' : V} (hb : B5 G T R L b) (hb' : B5 G T R L b') (hne : b ≠ b') : G.Adj b b' := by
  have hL := s.L4
  exact s.h.cl (R (L - 1)) (s.int _ (by omega) (by omega)).1 (s.int _ (by omega) (by omega)).2
    b b' hb.1 hb'.1 hb.2.1.symm hb'.2.1.symm hne
theorem AB_ne {a b : V} (ha : A5 G T R L a) (hb : B5 G T R L b) : a ≠ b := by
  have hL := s.L4
  intro e; subst e; exact hb.2.2 1 le_rfl (by omega) ha.2.1
theorem AB {a b : V} (ha : A5 G T R L a) (hb : B5 G T R L b) : ¬ G.Adj a b := by
  have hL := s.L4
  intro hab
  have hH := hole_of_append (s.ip.sub 1 (L - 1) (by omega) (by omega)) (pair2_IP hab.symm) ?_ ?_
    (by omega)
  · obtain ⟨r, hr⟩ := hH.even s.h.berge.1
    obtain ⟨r', hr'⟩ := s.hev _ _ s.hR
    omega
  · intro i j hi hj e
    interval_cases j
    · rw [pair2_zero] at e; exact s.ne_int hb.1 (i := 1 + i) (by omega) (by omega) e.symm
    · rw [pair2_one] at e; exact s.ne_int ha.1 (i := 1 + i) (by omega) (by omega) e.symm
  · intro i j hi hj
    interval_cases j
    · rw [pair2_zero]
      constructor
      · intro hh
        by_contra hne
        exact hb.2.2 (1 + i) (by omega) (by omega) hh.symm
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · rw [show 1 + i = L - 1 by omega]; exact hb.2.1.symm
        · exact absurd h2 (by decide)
    · rw [pair2_one]
      constructor
      · intro hh
        by_contra hne
        exact ha.2.2 (1 + i) (by omega) (by omega) hh.symm
      · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · exact absurd h2 (by decide)
        · rw [h1]; exact ha.2.1.symm
theorem oneA {v : V} (hv : XC G T v) (hvA : ¬ A5 G T R L v) (hvB : ¬ B5 G T R L v)
    (hnb : ∃ i, 0 < i ∧ i < L ∧ G.Adj v (R i)) {a : V} (ha : A5 G T R L a) (hne : a ≠ v) :
    G.Adj v a := by
  have hL := s.L4
  by_contra hn
  obtain ⟨i0, h1, h2, h3⟩ := hnb
  obtain ⟨i, hi1, hiL, hvi, himin⟩ := exists_min (P := fun i => G.Adj v (R i)) (i := 1)
    (j := L - 1) ⟨i0, by omega, by omega, h3⟩
  by_cases hiL' : i = L - 1
  · exact hvB ⟨hv, hiL' ▸ hvi, fun t h1 h2 => himin t h1 (by omega)⟩
  have hP1 := IP.append (IP.single G a) (s.ip.sub 1 i (by omega) (by omega)) (fun u t hu ht e =>
    s.ne_int ha.1 (i := 1 + t) (by omega) (by omega) e) (fun u t hu ht => by
      have hu0 : u = 0 := by omega
      subst hu0
      constructor
      · intro hh
        by_contra ht0
        exact ha.2.2 (1 + t) (by omega) (by omega) hh
      · rintro ⟨-, rfl⟩; exact ha.2.1)
  have hv1 : ∀ u, u ≤ 0 + (i - 1) + 1 →
      app (fun _ => a) 0 (fun t => R (1 + t)) u = if u = 0 then a else R u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [app_le le_rfl]; simp
    · rw [app_gt (by omega)]; simp only [hu0, if_false]; congr 1; omega
  have hP2 := IP.append hP1 (IP.single G v) (fun u t hu ht e => by
      rw [hv1 u hu] at e
      split_ifs at e with hu0
      · exact hne e
      · exact s.ne_int hv (i := u) (by omega) (by omega) e.symm) (fun u t hu ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      rw [hv1 u hu]
      split_ifs with hu0
      · subst hu0; exact iff_of_false (fun hh => hn hh.symm) (by omega)
      · constructor
        · intro hh
          by_contra hne'
          exact himin u (by omega) (by omega) hh.symm
        · rintro ⟨hu', -⟩; rw [hu', show 0 + (i - 1) + 1 = i by omega]; exact hvi.symm)
  have hO : Outer G T (app (app (fun _ => a) 0 (fun t => R (1 + t))) (0 + (i - 1) + 1)
      (fun _ => v)) (0 + (i - 1) + 1 + 0 + 1) := by
    refine ⟨hP2, by omega, by rw [app_le (by omega), hv1 0 (by omega)]; simpa using ha.1,
      by rw [app_gt (by omega)]; exact hv, fun t h1 h2 => ?_⟩
    rw [app_le (by omega), hv1 t (by omega), if_neg (by omega)]
    exact s.int t (by omega) (by omega)
  have := s.hmin _ _ hO
  omega
theorem oneB {v : V} (hv : XC G T v) (hvA : ¬ A5 G T R L v) (hvB : ¬ B5 G T R L v)
    (hnb : ∃ i, 0 < i ∧ i < L ∧ G.Adj v (R i)) {b : V} (hb : B5 G T R L b) (hne : b ≠ v) :
    G.Adj v b := by
  have hL := s.L4
  refine s.rev.oneA hv (fun hh => hvB ((s.revA v).mp hh)) (fun hh => hvA ((s.revB v).mp hh))
    ?_ ((s.revA b).mpr hb) hne
  obtain ⟨i, h1, h2, h3⟩ := hnb
  exact ⟨L - i, by omega, by omega, by simp only [Nat.sub_sub_self (by omega : i ≤ L)]; exact h3⟩
end S35
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
theorem mem_II {f : ℕ → V} {a b : ℕ} {x : V} :
    x ∈ (Finset.Icc a b).image f ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ f t = x := by
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t, h1, h2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨h1, h2⟩, rfl⟩
theorem mem_IIi {f : ℕ → V} {a b t : ℕ} (h1 : a ≤ t) (h2 : t ≤ b) :
    f t ∈ (Finset.Icc a b).image f := mem_II.mpr ⟨t, h1, h2, rfl⟩
theorem notall {v : V} (hv : v ∉ T) (hvN : ¬ XC G T v) : ¬ ∀ y ∈ T, G.Adj v y :=
  fun hh => hvN ⟨hv, hh⟩
structure PP (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) (p : ℕ → V) (m : ℕ) :
    Prop where
  hp : IP G p m
  h0 : A5 G T R L (p 0)
  hm : B5 G T R L (p m)
  hint : ∀ t, 0 < t → t < m → ¬ A5 G T R L (p t) ∧ ¬ B5 G T R L (p t)
  hodd : Odd m
namespace PP
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L) {p : ℕ → V} {m : ℕ} (P : PP G T R L p m)
include s P
theorem m3 : 3 ≤ m := by
  obtain ⟨r, hr⟩ := P.hodd
  by_contra hlt
  have : m = 1 := by omega
  subst this
  exact s.AB P.h0 P.hm ((P.hp.adj 0 1 (by omega) le_rfl).mpr (by omega))
theorem adjP {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : G.Adj (p i) (p j) ↔ (i + 1 = j ∨ j + 1 = i) :=
  P.hp.adj i j hi hj
theorem injP {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (e : p i = p j) : i = j := P.hp.inj i j hi hj e
theorem notT (t : ℕ) (ht : t ≤ m) : p t ∉ T := by
  have hm3 := P.m3 s
  intro htT
  by_cases h0 : t = 0
  · subst h0; exact P.h0.1.1 htT
  by_cases hmm : t = m
  · subst hmm; exact P.hm.1.1 htT
  have a1 := (P.adjP s (i := 0) (j := t) (by omega) ht).mp (P.h0.1.2 _ htT)
  have a2 := (P.adjP s (i := m) (j := t) le_rfl ht).mp (P.hm.1.2 _ htT)
  obtain ⟨r, hr⟩ := P.hodd
  omega
theorem anti (t : ℕ) (h1 : 0 < t) (h2 : t < m) (hx : XC G T (p t)) (i : ℕ) (hi1 : 0 < i)
    (hi2 : i < L) : ¬ G.Adj (p t) (R i) := by
  intro hh
  have hm3 := P.m3 s
  have hA := s.oneA hx (P.hint t h1 h2).1 (P.hint t h1 h2).2 ⟨i, hi1, hi2, hh⟩ P.h0
    (fun e => by have := P.injP s (by omega) (by omega) e; omega)
  have hB := s.oneB hx (P.hint t h1 h2).1 (P.hint t h1 h2).2 ⟨i, hi1, hi2, hh⟩ P.hm
    (fun e => by have := P.injP s (by omega) (by omega) e; omega)
  have a1 := (P.adjP s (i := t) (j := 0) (by omega) (by omega)).mp hA
  have a2 := (P.adjP s (i := t) (j := m) (by omega) le_rfl).mp hB
  obtain ⟨r, hr⟩ := P.hodd
  omega
theorem notRint {v : V} (hv : ∀ i, 0 < i → i < L → ¬ G.Adj v (R i)) (i : ℕ) (hi1 : 0 < i)
    (hi2 : i < L) : v ≠ R i := by
  have hL := s.L4
  intro e
  subst e
  by_cases hi : i = 1
  · subst hi; exact hv 2 (by omega) (by omega) ((s.adjR (by omega) (by omega)).mpr (by omega))
  · exact hv (i - 1) (by omega) (by omega) ((s.adjR (by omega) (by omega)).mpr (by omega))
theorem rev : PP G T (fun t => R (L - t)) L (fun t => p (m - t)) m := by
  refine ⟨P.hp.rev, ?_, ?_, fun t h1 h2 => ?_, P.hodd⟩
  · show A5 G T (fun t => R (L - t)) L (p (m - 0))
    rw [Nat.sub_zero, s.revA]; exact P.hm
  · show B5 G T (fun t => R (L - t)) L (p (m - m))
    rw [Nat.sub_self, s.revB]; exact P.h0
  · rw [s.revA, s.revB]
    exact ⟨(P.hint (m - t) (by omega) (by omega)).2, (P.hint (m - t) (by omega) (by omega)).1⟩
end PP
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace PP
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L) {p : ℕ → V} {m : ℕ} (P : PP G T R L p m)
include s P
theorem seg01_r1p2 (h1 : XC G T (p 1)) (h2 : ¬ XC G T (p 2)) : 5 ≤ m ∧ G.Adj (R 1) (p 2) := by
  have hL := s.L4
  have hm3 := P.m3 s
  have h2T := P.notT s 2 (by omega)
  have hm5 : 5 ≤ m := by
    by_contra hlt
    have hm : m = 3 := by obtain ⟨r, hr⟩ := P.hodd; omega
    subst hm
    have hO : Outer G T (fun t => p (1 + t)) 2 := ⟨P.hp.sub 1 3 (by omega) le_rfl, le_rfl, h1,
      P.hm.1, fun t a b => by
        have : t = 1 := by omega
        subst this; exact ⟨h2T, h2⟩⟩
    have := s.hmin _ _ hO
    omega
  refine ⟨hm5, ?_⟩
  by_contra hn
  have an1 := P.anti s 1 (by omega) (by omega) h1
  have p2R : ∀ i, 0 < i → i < L → p 2 ≠ R i := fun i a b e =>
    an1 i a b (e ▸ (P.adjP s (by omega) (by omega)).mpr (by omega))
  set X : Finset V := (Finset.Icc 2 (L - 1)).image R ∪ (Finset.Icc 3 m).image p with hX
  have hXc : Conn G X := Conn.union (Conn.ip s.ip (by omega)) (Conn.ip P.hp le_rfl) (R (L - 1))
    (p m) (mem_IIi (by omega) le_rfl) (mem_IIi (by omega) le_rfl) (Or.inr P.hm.2.1.symm)
  have hmem : ∀ x ∈ X, (∃ i, 2 ≤ i ∧ i ≤ L - 1 ∧ R i = x) ∨ (∃ t, 3 ≤ t ∧ t ≤ m ∧ p t = x) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (mem_II.mp hx)
    · exact Or.inr (mem_II.mp hx)
  obtain ⟨y, hyT, hy⟩ := ep24 s.h.f7 (R 1) (p 0) (p 1) (p 2) P.h0.2.1.symm
    ((P.adjP s (by omega) (by omega)).mpr (by omega)) ((P.adjP s (by omega) (by omega)).mpr
      (by omega)) (fun hh => an1 1 (by omega) (by omega) hh.symm) hn
    (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega) X T
    (Finset.disjoint_left.mpr fun x hx hxT => by
      rcases hmem x hx with ⟨i, a, b, rfl⟩ | ⟨t, a, b, rfl⟩
      · exact (s.int i (by omega) (by omega)).1 hxT
      · exact P.notT s t b hxT)
    hXc s.h.ac
    (fun hx => by
      rcases hmem _ hx with ⟨i, a, b, e⟩ | ⟨t, a, b, e⟩
      · have := s.injR (by omega) (by omega) e; omega
      · have := (P.adjP s (i := 0) (j := t) (by omega) b).mp (e ▸ P.h0.2.1); omega)
    (fun hx => by
      rcases hmem _ hx with ⟨i, a, b, e⟩ | ⟨t, a, b, e⟩
      · exact s.ne_int P.h0.1 (i := i) (by omega) (by omega) e.symm
      · have := P.injP s b (by omega) e; omega)
    (fun hx => by
      rcases hmem _ hx with ⟨i, a, b, e⟩ | ⟨t, a, b, e⟩
      · exact s.ne_int h1 (i := i) (by omega) (by omega) e.symm
      · have := P.injP s b (by omega) e; omega)
    (fun hx => by
      rcases hmem _ hx with ⟨i, a, b, e⟩ | ⟨t, a, b, e⟩
      · exact p2R i (by omega) (by omega) e.symm
      · have := P.injP s b (by omega) e; omega)
    (s.int 1 (by omega) (by omega)).1 P.h0.1.1 h1.1 h2T P.h0.1.2 h1.2
    (fun x hx => by
      rcases hmem x hx with ⟨i, a, b, rfl⟩ | ⟨t, a, b, rfl⟩
      · exact P.h0.2.2 i a (by omega)
      · intro hh; have := (P.adjP s (by omega) b).mp hh; omega)
    (fun x hx => by
      rcases hmem x hx with ⟨i, a, b, rfl⟩ | ⟨t, a, b, rfl⟩
      · exact an1 i (by omega) (by omega)
      · intro hh; have := (P.adjP s (by omega) b).mp hh; omega)
    (notall (s.int 1 (by omega) (by omega)).1 (s.int 1 (by omega) (by omega)).2)
    (notall h2T h2)
    ⟨R 2, Finset.mem_union_left _ (mem_IIi le_rfl (by omega)),
      (s.adjR (by omega) (by omega)).mpr (by omega)⟩
    ⟨p 3, Finset.mem_union_right _ (mem_IIi le_rfl (by omega)),
      (P.adjP s (by omega) (by omega)).mpr (by omega)⟩
  exact hy (p m) (Finset.mem_union_right _ (mem_IIi (by omega) le_rfl)) (P.hm.1.2 y hyT).symm
theorem tail_even (h1 : XC G T (p 1)) (h2 : ¬ XC G T (p 2)) {q : ℕ → V} {k : ℕ} (hq : IP G q k)
    (hk : 1 ≤ k) (hqk : q k = p 2) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ L - 1)
    (hpi : G.Adj (p 2) (R i)) (hmax : ∀ u, i < u → u ≤ L - 1 → ¬ G.Adj (p 2) (R u))
    (hqR : ∀ a, a < k → ∀ u, i ≤ u → u ≤ L - 1 → ¬ G.Adj (q a) (R u) ∧ q a ≠ R u)
    (hqm : ∀ a, a ≤ k → ¬ G.Adj (q a) (p m) ∧ q a ≠ p m) (hq0 : XC G T (q 0))
    (hqint : ∀ a, 0 < a → a ≤ k → q a ∉ T ∧ ¬ XC G T (q a)) :
    Even (k + (L - 1 - i) + 1 + 0 + 1) := by
  have hL := s.L4
  have hm3 := P.m3 s
  have an1 := P.anti s 1 (by omega) (by omega) h1
  have p2R : ∀ i, 0 < i → i < L → p 2 ≠ R i := fun i a b e =>
    an1 i a b (e ▸ (P.adjP s (by omega) (by omega)).mpr (by omega))
  have W1 := IP.append hq (s.ip.sub i (L - 1) hi2 (by omega)) (fun a u ha hu => by
      by_cases hak : a = k
      · subst hak; rw [hqk]; exact p2R (i + u) (by omega) (by omega)
      · exact (hqR a (by omega) (i + u) (by omega) (by omega)).2) (fun a u ha hu => by
      by_cases hak : a = k
      · subst hak; rw [hqk]
        constructor
        · intro hh
          by_contra hu0
          exact hmax (i + u) (by omega) (by omega) hh
        · rintro ⟨-, rfl⟩; exact hpi
      · exact iff_of_false (hqR a (by omega) (i + u) (by omega) (by omega)).1 (by omega))
  have hv : ∀ a, a ≤ k + (L - 1 - i) + 1 →
      app q k (fun u => R (i + u)) a = if a ≤ k then q a else R (i + a - k - 1) := by
    intro a ha
    by_cases hak : a ≤ k
    · rw [app_le hak, if_pos hak]
    · rw [app_gt (by omega), if_neg hak]; congr 1; omega
  have W2 := IP.append W1 (IP.single G (p m)) (fun a u ha hu => by
      rw [hv a ha]
      split_ifs with hak
      · exact (hqm a hak).2
      · exact fun e => s.ne_int P.hm.1 (i := i + a - k - 1) (by omega) (by omega) e.symm) (fun a u ha hu => by
      have hu0 : u = 0 := by omega
      subst hu0
      rw [hv a ha]
      split_ifs with hak
      · exact iff_of_false (hqm a hak).1 (by omega)
      · constructor
        · intro hh
          by_contra hne
          exact P.hm.2.2 (i + a - k - 1) (by omega) (by omega) hh.symm
        · rintro ⟨ha', -⟩
          rw [show i + a - k - 1 = L - 1 by omega]; exact P.hm.2.1.symm)
  refine s.hev _ _ ⟨W2, by omega, ?_, ?_, fun a ha1 ha2 => ?_⟩
  · rw [app_le (by omega), hv 0 (by omega), if_pos (by omega)]; exact hq0
  · rw [app_gt (by omega)]; exact P.hm.1
  · rw [app_le (by omega), hv a (by omega)]
    split_ifs with hak
    · exact hqint a ha1 hak
    · exact s.int _ (by omega) (by omega)
theorem seg01 (h1 : XC G T (p 1)) (h2 : ¬ XC G T (p 2)) : False := by
  have hL := s.L4
  have hm3 := P.m3 s
  obtain ⟨hm5, hr1p2⟩ := P.seg01_r1p2 s h1 h2
  have h2T := P.notT s 2 (by omega)
  have an1 := P.anti s 1 (by omega) (by omega) h1
  have p2R : ∀ i, 0 < i → i < L → p 2 ≠ R i := fun i a b e =>
    an1 i a b (e ▸ (P.adjP s (by omega) (by omega)).mpr (by omega))
  obtain ⟨i, hi1, hi2, hpi, himax⟩ := exists_max (P := fun i => G.Adj (p 2) (R i)) (i := 1)
    (j := L - 1) ⟨1, le_rfl, by omega, hr1p2.symm⟩
  have hp12 : G.Adj (p 1) (p 2) := (P.adjP s (by omega) (by omega)).mpr (by omega)
  have hEv := P.tail_even s h1 h2 (pair2_IP hp12) le_rfl (by simp) hi1 hi2 hpi himax
    (fun a ha u hu1 hu2 => by
      have : a = 0 := by omega
      subst this; rw [pair2_zero]
      exact ⟨an1 u (by omega) (by omega), s.ne_int h1 (by omega) (by omega)⟩)
    (fun a ha => by
      interval_cases a
      · rw [pair2_zero]
        exact ⟨fun hh => by have := (P.adjP s (by omega) le_rfl).mp hh; omega,
          fun e => by have := P.injP s (by omega) le_rfl e; omega⟩
      · rw [pair2_one]
        exact ⟨fun hh => by have := (P.adjP s (by omega) le_rfl).mp hh; omega,
          fun e => by have := P.injP s (by omega) le_rfl e; omega⟩)
    (by simpa using h1) (fun a ha1 ha2 => by
      have : a = 1 := by omega
      subst this; rw [pair2_one]; exact ⟨h2T, h2⟩)
  have hLe : Even L := s.hev _ _ s.hR
  have hie : Even i := by
    obtain ⟨r, hr⟩ := hEv
    obtain ⟨r', hr'⟩ := hLe
    exact ⟨r' - r + 1, by omega⟩
  have hi2' : i = 2 := by
    by_contra hne
    have hi4 : 4 ≤ i := by obtain ⟨r, hr⟩ := hie; omega
    have hf3 := IP3 P.h0.2.1 hr1p2 (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega)
      (fun e => by have := P.injP s (by omega) (by omega) e; omega)
    have hEv' := P.tail_even s h1 h2 hf3 (by omega) (by simp) hi1 hi2 hpi himax
      (fun a ha u hu1 hu2 => by
        interval_cases a
        · simp only [f3_0]
          exact ⟨P.h0.2.2 u (by omega) (by omega), s.ne_int P.h0.1 (by omega) (by omega)⟩
        · simp only [f3_1]
          exact ⟨fun hh => by have := (s.adjR (by omega) (by omega)).mp hh; omega,
            fun e => by have := s.injR (by omega) (by omega) e; omega⟩)
      (fun a ha => by
        interval_cases a
        · simp only [f3_0]
          exact ⟨fun hh => by have := (P.adjP s (by omega) le_rfl).mp hh; omega,
            fun e => by have := P.injP s (by omega) le_rfl e; omega⟩
        · simp only [f3_1]
          exact ⟨fun hh => P.hm.2.2 1 le_rfl (by omega) hh.symm,
            fun e => s.ne_int P.hm.1 (i := 1) (by omega) (by omega) e.symm⟩
        · simp only [f3_2]
          exact ⟨fun hh => by have := (P.adjP s (by omega) le_rfl).mp hh; omega,
            fun e => by have := P.injP s (by omega) le_rfl e; omega⟩)
      (by simpa using P.h0.1) (fun a ha1 ha2 => by
        interval_cases a
        · simp only [f3_1]; exact s.int 1 (by omega) (by omega)
        · simp only [f3_2]; exact ⟨h2T, h2⟩)
    obtain ⟨r, hr⟩ := hEv'
    obtain ⟨r', hr'⟩ := hie
    obtain ⟨r'', hr''⟩ := hLe
    omega
  subst hi2'
  obtain ⟨-, t, htT, ht1, ht2⟩ := s.h.lem33 s.ip s.L4 s.R0 s.RL (s.int 1 (by omega) (by omega)).2
    (s.int 2 (by omega) (by omega)).2
  have hp0t : G.Adj (p 0) t := P.h0.1.2 t htT
  have hp1t : G.Adj (p 1) t := h1.2 t htT
  have hpmt : G.Adj (p m) t := P.hm.1.2 t htT
  set F4 : Finset V := insert (p m) (insert (p 1) (insert (p 0) {t})) with hF4
  have hF4c : Conn G F4 :=
    Conn.insert (Conn.insert (Conn.insert (Conn.singleton G t) (p 0) t (by simp) hp0t)
      (p 1) t (by simp) hp1t) (p m) t (by simp) hpmt
  set F : Finset V := F4 ∪ (Finset.Icc 3 (L - 1)).image R with hF
  have hFc : Conn G F := Conn.union hF4c (Conn.ip s.ip (by omega)) (p m) (R (L - 1)) (by simp [hF4])
    (mem_IIi (by omega) le_rfl) (Or.inr P.hm.2.1)
  have hmem : ∀ w ∈ F, w = p m ∨ w = p 1 ∨ w = p 0 ∨ w = t ∨
      (∃ j, 3 ≤ j ∧ j ≤ L - 1 ∧ R j = w) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · simp only [hF4, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_II.mp hw))))
  have r1T := s.int 1 (by omega) (by omega)
  have r2T := s.int 2 (by omega) (by omega)
  have notF : ∀ v, v ∉ T → ¬ XC G T v → (∀ j, 3 ≤ j → j ≤ L - 1 → v ≠ R j) → v ∉ F := by
    intro v hv hvN hvR hvF
    rcases hmem v hvF with rfl | rfl | rfl | rfl | ⟨j, a, b, e⟩
    · exact hvN P.hm.1
    · exact hvN h1
    · exact hvN P.h0.1
    · exact hv htT
    · exact hvR j a b e.symm
  refine no_catch3 s.h.f7 (R 1) (R 2) (p 2) ((s.adjR (by omega) (by omega)).mpr (by omega))
    hr1p2 hpi.symm F hFc
    (notF _ r1T.1 r1T.2 (fun j a b e => by have := s.injR (by omega) (by omega) e; omega))
    (notF _ r2T.1 r2T.2 (fun j a b e => by have := s.injR (by omega) (by omega) e; omega))
    (notF _ h2T h2 (fun j a b => p2R j (by omega) (by omega)))
    ⟨p 0, Finset.mem_union_left _ (by simp [hF4]), P.h0.2.1.symm⟩
    ⟨R 3, Finset.mem_union_right _ (mem_IIi le_rfl (by omega)),
      (s.adjR (by omega) (by omega)).mpr (by omega)⟩
    ⟨p 1, Finset.mem_union_left _ (by simp [hF4]), hp12.symm⟩ ?_ (p 0) (R 3) ?_ ?_
    (P.h0.2.2 3 (by omega) (by omega))
  · 
    intro w hw
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · rcases hmem w hw with rfl | rfl | rfl | rfl | ⟨j, a, b, rfl⟩
      · exact absurd hh.symm (P.hm.2.2 1 le_rfl (by omega))
      · exact absurd hh.symm (an1 1 (by omega) (by omega))
      · exact ⟨fun h' => P.h0.2.2 2 le_rfl (by omega) h'.symm,
          fun h' => by have := (P.adjP s (by omega) (by omega)).mp h'; omega⟩
      · exact absurd hh.symm ht1
      · have := (s.adjR (by omega) (by omega)).mp hh; omega
    · rcases hmem w hw with rfl | rfl | rfl | rfl | ⟨j, a, b, rfl⟩
      · exact absurd hh.symm (P.hm.2.2 2 (by omega) (by omega))
      · exact absurd hh.symm (an1 2 (by omega) (by omega))
      · exact absurd hh.symm (P.h0.2.2 2 le_rfl (by omega))
      · exact absurd hh.symm ht2
      · have hj : j = 3 := by have := (s.adjR (by omega) (by omega)).mp hh; omega
        subst hj
        exact fun h' => himax 3 (by omega) (by omega) h'
  · intro w hw hh
    rcases hmem w hw with rfl | rfl | rfl | rfl | ⟨j, a, b, rfl⟩
    · exact absurd hh.symm (P.hm.2.2 1 le_rfl (by omega))
    · exact absurd hh.symm (an1 1 (by omega) (by omega))
    · rfl
    · exact absurd hh.symm ht1
    · have := (s.adjR (by omega) (by omega)).mp hh; omega
  · intro w hw hh
    rcases hmem w hw with rfl | rfl | rfl | rfl | ⟨j, a, b, rfl⟩
    · exact absurd hh.symm (P.hm.2.2 2 (by omega) (by omega))
    · exact absurd hh.symm (an1 2 (by omega) (by omega))
    · exact absurd hh.symm (P.h0.2.2 2 le_rfl (by omega))
    · exact absurd hh.symm ht2
    · have hj : j = 3 := by have := (s.adjR (by omega) (by omega)).mp hh; omega
      subst hj; rfl
end PP
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace PP
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L) {p : ℕ → V} {m : ℕ} (P : PP G T R L p m)
include s P
theorem notR_of_adj {v w : V} (hw : ∀ r, 0 < r → r < L → ¬ G.Adj w (R r)) (hvw : G.Adj v w)
    (r : ℕ) (h1 : 0 < r) (h2 : r < L) : v ≠ R r := fun e => hw r h1 h2 (e ▸ hvw.symm)
theorem segmid (i : ℕ) (hi2 : 2 ≤ i) (him : i + 3 ≤ m) (hxi : XC G T (p i))
    (hxi1 : XC G T (p (i + 1))) (hn1 : ¬ XC G T (p (i - 1))) (hn2 : ¬ XC G T (p (i + 2))) :
    False := by
  have hL := s.L4
  have hm3 := P.m3 s
  have ai := P.anti s i (by omega) (by omega) hxi
  have ai1 := P.anti s (i + 1) (by omega) (by omega) hxi1
  set X : Finset V := ((Finset.Icc 1 (L - 1)).image R ∪ (Finset.Icc 0 (i - 2)).image p) ∪
    (Finset.Icc (i + 3) m).image p with hX
  have hXc : Conn G X := Conn.union (Conn.union (Conn.ip s.ip (by omega)) (Conn.ip P.hp (by omega))
    (R 1) (p 0) (mem_IIi le_rfl (by omega)) (mem_IIi le_rfl (by omega)) (Or.inr P.h0.2.1.symm))
    (Conn.ip P.hp le_rfl) (R (L - 1)) (p m)
    (Finset.mem_union_left _ (mem_IIi (by omega) le_rfl)) (mem_IIi (by omega) le_rfl)
    (Or.inr P.hm.2.1.symm)
  have hmem : ∀ x ∈ X, (∃ r, 1 ≤ r ∧ r ≤ L - 1 ∧ R r = x) ∨ (∃ t, t ≤ i - 2 ∧ p t = x) ∨
      (∃ t, i + 3 ≤ t ∧ t ≤ m ∧ p t = x) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Or.inl (mem_II.mp hx)
      · obtain ⟨t, -, b, e⟩ := mem_II.mp hx; exact Or.inr (Or.inl ⟨t, b, e⟩)
    · exact Or.inr (Or.inr (mem_II.mp hx))
  have hnotX : ∀ u, u ≤ m → i - 2 < u → u < i + 3 → (∀ r, 0 < r → r < L → p u ≠ R r) →
      p u ∉ X := by
    intro u hu h1 h2 hR hx
    rcases hmem _ hx with ⟨r, a, b, e⟩ | ⟨t, a, e⟩ | ⟨t, a, b, e⟩
    · exact hR r (by omega) (by omega) e.symm
    · have := P.injP s (by omega) hu e; omega
    · have := P.injP s b hu e; omega
  have nX1 := hnotX (i - 1) (by omega) (by omega) (by omega)
    (P.notR_of_adj s ai ((P.adjP s (by omega) (by omega)).mpr (by omega)))
  have nX2 := hnotX i (by omega) (by omega) (by omega) (fun r a b => s.ne_int hxi a b)
  have nX3 := hnotX (i + 1) (by omega) (by omega) (by omega) (fun r a b => s.ne_int hxi1 a b)
  have nX4 := hnotX (i + 2) (by omega) (by omega) (by omega)
    (P.notR_of_adj s ai1 ((P.adjP s (by omega) (by omega)).mpr (by omega)))
  have hfar : ∀ u, u ≤ m → (u = i ∨ u = i + 1) → ∀ x ∈ X, ¬ G.Adj (p u) x := by
    intro u hu hu' x hx hh
    rcases hmem x hx with ⟨r, a, b, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, b, rfl⟩
    · rcases hu' with rfl | rfl
      · exact ai r (by omega) (by omega) hh
      · exact ai1 r (by omega) (by omega) hh
    · have := (P.adjP s hu (by omega)).mp hh; omega
    · have := (P.adjP s hu b).mp hh; omega
  obtain ⟨y, hyT, hy⟩ := ep24 s.h.f7 (p (i - 1)) (p i) (p (i + 1)) (p (i + 2))
    ((P.adjP s (by omega) (by omega)).mpr (by omega)) ((P.adjP s (by omega) (by omega)).mpr
      (by omega)) ((P.adjP s (by omega) (by omega)).mpr (by omega))
    (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega)
    (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega)
    (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega) X T
    (Finset.disjoint_left.mpr fun x hx hxT => by
      rcases hmem x hx with ⟨r, a, b, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, b, rfl⟩
      · exact (s.int r (by omega) (by omega)).1 hxT
      · exact P.notT s t (by omega) hxT
      · exact P.notT s t b hxT)
    hXc s.h.ac nX1 nX2 nX3 nX4 (P.notT s _ (by omega)) (P.notT s _ (by omega))
    (P.notT s _ (by omega)) (P.notT s _ (by omega)) hxi.2 hxi1.2
    (hfar i (by omega) (Or.inl rfl)) (hfar (i + 1) (by omega) (Or.inr rfl))
    (notall (P.notT s _ (by omega)) hn1) (notall (P.notT s _ (by omega)) hn2)
    ⟨p (i - 2), Finset.mem_union_left _ (Finset.mem_union_right _ (mem_IIi (by omega) le_rfl)),
      (P.adjP s (by omega) (by omega)).mpr (by omega)⟩
    ⟨p (i + 3), Finset.mem_union_right _ (mem_IIi le_rfl him),
      (P.adjP s (by omega) (by omega)).mpr (by omega)⟩
  exact hy (p 0) (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_IIi le_rfl (by omega))))
    (P.h0.1.2 y hyT).symm
end PP
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace PP
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L) {p : ℕ → V} {m : ℕ} (P : PP G T R L p m)
include s P
theorem segwheel (i j : ℕ) (hij : i + 3 ≤ j) (hjm : j ≤ m) (hodd : Odd (j - i))
    (hseg : ∀ t, i ≤ t → t ≤ j → XC G T (p t)) (hL' : i = 0 ∨ ¬ XC G T (p (i - 1)))
    (hR' : j = m ∨ ¬ XC G T (p (j + 1))) : False := by
  have hL := s.L4
  have hm3 := P.m3 s
  obtain ⟨i', hi'0, hi'i, hnbi', hi'max⟩ := exists_max
    (P := fun t => ∃ r, 0 < r ∧ r < L ∧ G.Adj (p t) (R r)) (i := 0) (j := i)
    ⟨0, le_rfl, Nat.zero_le _, ⟨1, by omega, by omega, P.h0.2.1⟩⟩
  obtain ⟨j', hj'j, hj'm, hnbj', hj'min⟩ := exists_min
    (P := fun t => ∃ r, 0 < r ∧ r < L ∧ G.Adj (p t) (R r)) (i := j) (j := m)
    ⟨m, hjm, le_rfl, ⟨L - 1, by omega, by omega, P.hm.2.1⟩⟩
  have hnone : ∀ t, i' < t → t < j' → ∀ r, 0 < r → r < L → ¬ G.Adj (p t) (R r) := by
    intro t h1 h2 r hr1 hr2 hh
    by_cases ht1 : t ≤ i
    · exact hi'max t h1 ht1 ⟨r, hr1, hr2, hh⟩
    by_cases ht2 : j ≤ t
    · exact hj'min t ht2 h2 ⟨r, hr1, hr2, hh⟩
    exact P.anti s t (by omega) (by omega) (hseg t (by omega) (by omega)) r hr1 hr2 hh
  have hnotR : ∀ t, i' ≤ t → t ≤ j' → ∀ r, 0 < r → r < L → p t ≠ R r := by
    intro t h1 h2
    by_cases hti : i' < t ∧ t < j'
    · exact P.notRint s (hnone t hti.1 hti.2)
    by_cases ht : t = i'
    · subst ht
      by_cases hii : t = i
      · subst hii; exact fun r a b => s.ne_int (hseg t le_rfl (by omega)) a b
      · exact P.notR_of_adj s (hnone (t + 1) (by omega) (by omega))
          ((P.adjP s (by omega) (by omega)).mpr (by omega))
    · have ht' : t = j' := by omega
      subst ht'
      by_cases hjj : t = j
      · subst hjj; exact fun r a b => s.ne_int (hseg t (by omega) le_rfl) a b
      · exact P.notR_of_adj s (hnone (t - 1) (by omega) (by omega))
          ((P.adjP s (by omega) (by omega)).mpr (by omega))
  obtain ⟨r1, hr11, hr12, hr1⟩ := hnbi'
  obtain ⟨r2, hr21, hr22, hr2⟩ := hnbj'
  have hmemR : ∀ x, x ∈ (Finset.Icc 1 (L - 1)).image R → ∃ r, 0 < r ∧ r < L ∧ R r = x := by
    intro x hx; obtain ⟨r, a, b, e⟩ := mem_II.mp hx; exact ⟨r, by omega, by omega, e⟩
  obtain ⟨ℓ, q, hq, hq0, hql, hl2, hqint⟩ := path_through (H := G) (Conn.ip s.ip (i := 1)
    (j := L - 1) (by omega))
    (fun hx => by obtain ⟨r, a, b, e⟩ := hmemR _ hx; exact hnotR i' le_rfl (by omega) r a b e.symm)
    (fun hx => by obtain ⟨r, a, b, e⟩ := hmemR _ hx; exact hnotR j' (by omega) le_rfl r a b e.symm)
    (fun e => by have := P.injP s (by omega) (by omega) e; omega)
    (fun hh => by have := (P.adjP s (by omega) (by omega)).mp hh; omega)
    (mem_IIi (f := R) (a := 1) (b := L - 1) (t := r1) (by omega) (by omega))
    (mem_IIi (f := R) (a := 1) (b := L - 1) (t := r2) (by omega) (by omega)) hr1 hr2
  have hqR : ∀ u, 0 < u → u < ℓ → ∃ r, 0 < r ∧ r < L ∧ q u = R r := by
    intro u h1 h2
    obtain ⟨r, a, b, e⟩ := hmemR _ (hqint u h1 h2)
    exact ⟨r, a, b, e.symm⟩
  have hC := hole_of_append (P.hp.sub i' j' (by omega) hj'm) (hq.rev.sub 1 (ℓ - 1) (by omega)
    (by omega)) (fun a b ha hb e => by
      obtain ⟨r, r1', r2', hr⟩ := hqR (ℓ - (1 + b)) (by omega) (by omega)
      exact hnotR (i' + a) (by omega) (by omega) r r1' r2' (e.trans hr)) (fun a b ha hb => by
      show G.Adj (p (i' + a)) (q (ℓ - (1 + b))) ↔ _
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.add_zero, ← hq0, hq.adj 0 _ (by omega) (by omega)]
        omega
      by_cases haj : a = j' - i'
      · subst haj
        rw [show i' + (j' - i') = j' by omega, ← hql, hq.adj ℓ _ le_rfl (by omega)]
        omega
      obtain ⟨r, r1', r2', hr⟩ := hqR (ℓ - (1 + b)) (by omega) (by omega)
      rw [hr]
      exact iff_of_false (hnone (i' + a) (by omega) (by omega) r r1' r2') (by omega))
    (by omega)
  set mC := j' - i' + (ℓ - 1 - 1) + 2 with hmC
  set C := app (fun t => p (i' + t)) (j' - i') (fun t => (fun t => q (ℓ - t)) (1 + t)) with hCdef
  have Cv : ∀ a, a ≤ j' - i' → C a = p (i' + a) := fun a ha => app_le ha
  have Cq : ∀ b, C (j' - i' + 1 + b) = q (ℓ - (1 + b)) := by
    intro b
    rw [hCdef, app_gt (by omega)]
    show q (ℓ - (1 + (j' - i' + 1 + b - (j' - i') - 1))) = _
    congr 2; omega
  have hEC := hC.even s.h.berge.1
  have h6 : 6 ≤ mC := by obtain ⟨r, hr⟩ := hEC; omega
  have notallR : ∀ b, b ≤ ℓ - 1 - 1 → ¬ ∀ y ∈ T, G.Adj (C (j' - i' + 1 + b)) y := by
    intro b hb
    rw [Cq b]
    obtain ⟨r, r1', r2', hr⟩ := hqR (ℓ - (1 + b)) (by omega) (by omega)
    rw [hr]
    exact notall (s.int r r1' r2').1 (s.int r r1' r2').2
  have hXCv : ∀ t, i ≤ t → t ≤ j → ∀ y ∈ T, G.Adj (C (t - i')) y := by
    intro t h1 h2 y hy
    rw [Cv (t - i') (by omega), show i' + (t - i') = t by omega]
    exact (hseg t h1 h2).2 y hy
  refine F7.noOW s.h.f7 (oddWheel_of_IHole hC h6 s.h.ac ?_ (i - i') (i - i' + 2) (by omega)
    (by omega) (hXCv i le_rfl (by omega))
    (by have := hXCv (i + 1) (by omega) (by omega); rwa [show i + 1 - i' = i - i' + 1 by omega]
      at this)
    (by have := hXCv (i + 2) (by omega) (by omega); rwa [show i + 2 - i' = i - i' + 2 by omega]
      at this)
    (by have := hXCv (i + 3) (by omega) (by omega); rwa [show i + 3 - i' = i - i' + 2 + 1 by omega]
      at this)
    (i - i') (j - i) hodd (by omega) ?_ ?_ ?_)
  · intro a ha
    by_cases haj : a ≤ j' - i'
    · rw [Cv a haj]; exact P.notT s _ (by omega)
    · have := Cq (a - (j' - i' + 1))
      rw [show j' - i' + 1 + (a - (j' - i' + 1)) = a by omega] at this
      rw [this]
      obtain ⟨r, r1', r2', hr⟩ := hqR (ℓ - (1 + (a - (j' - i' + 1)))) (by omega) (by omega)
      rw [hr]; exact (s.int r r1' r2').1
  · intro t ht
    have := hXCv (i + t) (by omega) (by omega)
    rwa [show i + t - i' = i - i' + t by omega] at this
  · by_cases hii : i' = i
    · have e : (i - i' + mC - 1) % mC = j' - i' + 1 + (ℓ - 1 - 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e]; exact notallR _ le_rfl
    · have e : (i - i' + mC - 1) % mC = i - 1 - i' := by
        rw [show i - i' + mC - 1 = (i - 1 - i') + mC by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [e, Cv _ (by omega), show i' + (i - 1 - i') = i - 1 by omega]
      rcases hL' with h0 | hn
      · omega
      · exact notall (P.notT s _ (by omega)) hn
  · by_cases hjj : j' = j
    · rw [show i - i' + (j - i) + 1 = j' - i' + 1 + 0 by omega]; exact notallR 0 (by omega)
    · rw [show i - i' + (j - i) + 1 = j + 1 - i' by omega, Cv _ (by omega),
        show i' + (j + 1 - i') = j + 1 by omega]
      rcases hR' with h0 | hn
      · omega
      · exact notall (P.notT s _ (by omega)) hn
end PP
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem even_AB {p : ℕ → V} {m : ℕ} (hp : IP G p m) (h0 : A5 G T R L (p 0))
    (hm : B5 G T R L (p m)) (hint : ∀ t, 0 < t → t < m → ¬ A5 G T R L (p t) ∧ ¬ B5 G T R L (p t)) :
    Even m := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have P : PP G T R L p m := ⟨hp, h0, hm, hint, hodd⟩
  have hm3 := P.m3 s
  obtain ⟨i, j, -, hij, hjm, hoddij, hseg, hL', hR'⟩ := odd_segment s.h s.hev hp (P.notT s) hm.1
    m 0 (by simp) (Nat.zero_le _) h0.1 (by simpa using hodd)
  by_cases h3 : i + 3 ≤ j
  · exact P.segwheel s i j h3 hjm hoddij hseg (by simpa using hL') hR'
  have hj1 : j = i + 1 := by obtain ⟨r, hr⟩ := hoddij; omega
  subst hj1
  by_cases hi : i = 0
  · subst hi
    rcases hR' with h | h
    · omega
    · exact P.seg01 s (hseg 1 (by omega) le_rfl) h
  have hn1 : ¬ XC G T (p (i - 1)) := by
    rcases hL' with h | h
    · omega
    · exact h
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have : i - 1 = 0 := by omega
    rw [this] at hn1; exact hn1 h0.1
  by_cases hjm' : i + 1 = m
  · have h1 : XC G T ((fun t => p (m - t)) 1) := by
      show XC G T (p (m - 1)); rw [show m - 1 = i by omega]; exact hseg i le_rfl (by omega)
    have h2 : ¬ XC G T ((fun t => p (m - t)) 2) := by
      show ¬ XC G T (p (m - 2)); rw [show m - 2 = i - 1 by omega]; exact hn1
    exact (P.rev s).seg01 s.rev h1 h2
  rcases hR' with h | hn2
  · omega
  have him : i + 3 ≤ m := by
    by_contra hlt
    have : i + 1 + 1 = m := by omega
    rw [this] at hn2; exact hn2 hm.1
  exact P.segmid s i hi2 him (hseg i le_rfl (by omega)) (hseg (i + 1) (by omega) le_rfl) hn1 hn2
end S35
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
theorem ip_trunc {H : SimpleGraph V} {q : ℕ → V} {n n' : ℕ} (h : IP H q n) (hn : n' ≤ n) :
    IP H q n' :=
  ⟨fun i j hi hj e => h.inj i j (by omega) (by omega) e,
    fun i j hi hj => h.adj i j (by omega) (by omega)⟩
def Arr (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) (x y : V) : Prop :=
  ∃ n q, IP G q n ∧ q 0 = y ∧ B5 G T R L (q n) ∧
    ∀ t, 0 < t → t ≤ n → ¬ G.Adj x (q t) ∧ q t ≠ x
structure Cfg3 (G : SimpleGraph V) (T : Finset V) (R : ℕ → V) (L : ℕ) (x y : V) (p : ℕ → V)
    (m : ℕ) : Prop where
  ip : IP G p m
  h0 : p 0 = y
  hB : B5 G T R L (p m)
  hx : ∀ t, 0 < t → t ≤ m → ¬ G.Adj x (p t) ∧ p t ≠ x
  nB : ∀ t, t < m → ¬ B5 G T R L (p t)
  nA : ∀ t, 0 < t → t ≤ m → ¬ A5 G T R L (p t)
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem clean {x y : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y)
    (h : Arr G T R L x y) : ∃ m p, Cfg3 G T R L x y p m := by
  obtain ⟨n, q, hq, hq0, hqB, hqx⟩ := h
  obtain ⟨n', h1, h2, hB, hmin⟩ := exists_min (P := fun t => B5 G T R L (q t)) (i := 0) (j := n)
    ⟨n, Nat.zero_le _, le_rfl, hqB⟩
  refine ⟨n', q, ip_trunc hq h2, hq0, hB, fun t a b => hqx t a (by omega),
    fun t ht => hmin t (Nat.zero_le _) ht, fun t a b hA => ?_⟩
  exact (hqx t a (by omega)).1 (s.Acl hxA hA (fun e => (hqx t a (by omega)).2 e.symm))
end S35
namespace Cfg3
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L) {x y : V} {p : ℕ → V} {m : ℕ}
  (c : Cfg3 G T R L x y p m)
include s c
theorem m2 (hyA : A5 G T R L y) : 2 ≤ m ∧ Even m := by
  have hE : Even m := s.even_AB c.ip (c.h0 ▸ hyA) c.hB
    (fun t h1 h2 => ⟨c.nA t h1 h2.le, c.nB t h2⟩)
  refine ⟨?_, hE⟩
  by_contra hlt
  obtain ⟨r, hr⟩ := hE
  have : m = 0 := by omega
  subst this
  exact s.AB_ne hyA (c.h0 ▸ c.hB) rfl
theorem notT (hxA : A5 G T R L x) (t : ℕ) (h1 : 0 < t) (h2 : t ≤ m) : p t ∉ T :=
  fun hh => (c.hx t h1 h2).1 (hxA.1.2 _ hh)
theorem neR1 (hxA : A5 G T R L x) (t : ℕ) (h1 : 0 < t) (h2 : t ≤ m) : p t ≠ R 1 :=
  fun e => (c.hx t h1 h2).1 (e ▸ hxA.2.1)
theorem p1R (hyA : A5 G T R L y) (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ L) : p 1 ≠ R r := by
  have hm := c.m2 s hyA
  intro e
  by_cases hrL : r = L
  · subst hrL; exact c.nB 1 (by omega) (e ▸ s.BL)
  · have := c.ip.adj 0 1 (by omega) (by omega)
    rw [c.h0] at this
    exact hyA.2.2 r h1 (by omega) (e ▸ this.mpr (by omega))
theorem y_ne (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y) (t : ℕ) (h1 : 0 < t)
    (h2 : t ≤ m) : p t ≠ y := by
  intro e
  have := c.ip.inj 0 t (by omega) h2 (c.h0.trans e.symm)
  omega
end Cfg3
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem B_eq_or_adj {b b' : V} (hb : B5 G T R L b) (hb' : B5 G T R L b') : b = b' ∨ G.Adj b b' := by
  by_cases e : b = b'
  · exact Or.inl e
  · exact Or.inr (s.Bcl hb hb' e)
theorem arr_caseA {x y : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y)
    {p q : ℕ → V} {m n : ℕ} (cP : Cfg3 G T R L x y p m) (cQ : Cfg3 G T R L y x q n)
    (hn : ¬ G.Adj (p 1) (q 1)) : False := by
  have hL := s.L4
  have hm2 := (cP.m2 s hyA).1
  have hn2 := (cQ.m2 s hxA).1
  have r1T := s.int 1 (by omega) (by omega)
  have xy : G.Adj x y := s.Acl hxA hyA hxy
  have hp1y : G.Adj (p 1) y := by
    have := (cP.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cP.h0] at this
  have hq1x : G.Adj (q 1) x := by
    have := (cQ.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cQ.h0] at this
  set X : Finset V := ((Finset.Icc 2 m).image p ∪ (Finset.Icc 2 n).image q) ∪
    (Finset.Icc 2 L).image R with hX
  have hXc : Conn G X := Conn.union (Conn.union (Conn.ip cP.ip le_rfl) (Conn.ip cQ.ip le_rfl)
    (p m) (q n) (mem_IIi hm2 le_rfl) (mem_IIi hn2 le_rfl) (s.B_eq_or_adj cP.hB cQ.hB))
    (Conn.ip s.ip le_rfl) (p m) (R L) (Finset.mem_union_left _ (mem_IIi hm2 le_rfl))
    (mem_IIi (by omega) le_rfl) (s.B_eq_or_adj cP.hB s.BL)
  have hmem : ∀ z ∈ X, (∃ t, 2 ≤ t ∧ t ≤ m ∧ p t = z) ∨ (∃ t, 2 ≤ t ∧ t ≤ n ∧ q t = z) ∨
      (∃ r, 2 ≤ r ∧ r ≤ L ∧ R r = z) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact Or.inl (mem_II.mp hz)
      · exact Or.inr (Or.inl (mem_II.mp hz))
    · exact Or.inr (Or.inr (mem_II.mp hz))
  obtain ⟨t0, ht0, ht0a⟩ := s.h.nonnbr_c r1T.1 r1T.2
  set Y : Finset V := insert (R 1) T with hY
  have hYac : AC G Y := AC_of_conn ⟨R 1, Finset.mem_insert_self _ _⟩
    (Conn.insert (conn_of_AC s.h.ac) (R 1) t0 ht0 ht0a)
  have hmemY : ∀ w ∈ Y, w = R 1 ∨ w ∈ T := fun w hw => Finset.mem_insert.mp hw
  have RnotT : ∀ r, 2 ≤ r → r ≤ L → R r ∉ T ∧ R r ≠ R 1 := by
    intro r h1 h2
    refine ⟨fun hh => ?_, fun e => by have := s.injR (by omega) (by omega) e; omega⟩
    by_cases hr : r = L
    · subst hr; exact s.RL.1 hh
    · exact (s.int r (by omega) (by omega)).1 hh
  have yR : ∀ r, 2 ≤ r → r ≤ L → y ≠ R r ∧ ¬ G.Adj y (R r) := by
    intro r h1 h2
    by_cases hr : r = L
    · subst hr; exact ⟨s.AB_ne hyA s.BL, s.AB hyA s.BL⟩
    · exact ⟨s.ne_int hyA.1 (by omega) (by omega), hyA.2.2 r h1 (by omega)⟩
  have xR : ∀ r, 2 ≤ r → r ≤ L → x ≠ R r ∧ ¬ G.Adj x (R r) := by
    intro r h1 h2
    by_cases hr : r = L
    · subst hr; exact ⟨s.AB_ne hxA s.BL, s.AB hxA s.BL⟩
    · exact ⟨s.ne_int hxA.1 (by omega) (by omega), hxA.2.2 r h1 (by omega)⟩
  have notall1 : ∀ (u v : V) (w : V), A5 G T R L u → u ≠ w → ¬ G.Adj u w → w ∉ T →
      ¬ ∀ z ∈ Y, G.Adj w z := by
    intro u v w hu huw hn' hwT hh
    have hw : XC G T w := ⟨hwT, fun t ht => hh t (Finset.mem_insert_of_mem ht)⟩
    exact hn' (s.h.cl (R 1) r1T.1 r1T.2 u w hu.1 hw hu.2.1.symm
      (hh _ (Finset.mem_insert_self _ _)).symm huw)
  obtain ⟨w, hwY, hw⟩ := ep24 s.h.f7 (p 1) y x (q 1) hp1y xy.symm hq1x.symm
    (fun hh => (cP.hx 1 (by omega) (by omega)).1 hh.symm) hn
    (fun hh => (cQ.hx 1 (by omega) (by omega)).1 hh) X Y
    (Finset.disjoint_left.mpr fun z hz hzY => by
      rcases hmem z hz with ⟨t, a, b, rfl⟩ | ⟨t, a, b, rfl⟩ | ⟨r, a, b, rfl⟩
      · rcases hmemY _ hzY with e | e
        · exact cP.neR1 s hxA t (by omega) b e
        · exact cP.notT s hxA t (by omega) b e
      · rcases hmemY _ hzY with e | e
        · exact cQ.neR1 s hyA t (by omega) b e
        · exact cQ.notT s hyA t (by omega) b e
      · rcases hmemY _ hzY with e | e
        · exact (RnotT r a b).2 e
        · exact (RnotT r a b).1 e)
    hXc hYac
    (fun hz => by
      rcases hmem _ hz with ⟨t, a, b, e⟩ | ⟨t, a, b, e⟩ | ⟨r, a, b, e⟩
      · have := cP.ip.inj 1 t (by omega) b e.symm; omega
      · exact (cQ.hx t (by omega) b).1 (e ▸ hp1y.symm)
      · exact cP.p1R s hyA r a b e.symm)
    (fun hz => by
      rcases hmem _ hz with ⟨t, a, b, e⟩ | ⟨t, a, b, e⟩ | ⟨r, a, b, e⟩
      · exact cP.y_ne s hxA hyA hxy t (by omega) b e
      · exact (cQ.hx t (by omega) b).2 e
      · exact (yR r a b).1 e.symm)
    (fun hz => by
      rcases hmem _ hz with ⟨t, a, b, e⟩ | ⟨t, a, b, e⟩ | ⟨r, a, b, e⟩
      · exact (cP.hx t (by omega) b).2 e
      · exact cQ.y_ne s hyA hxA hxy.symm t (by omega) b e
      · exact (xR r a b).1 e.symm)
    (fun hz => by
      rcases hmem _ hz with ⟨t, a, b, e⟩ | ⟨t, a, b, e⟩ | ⟨r, a, b, e⟩
      · exact (cP.hx t (by omega) b).1 (e ▸ hq1x.symm)
      · have := cQ.ip.inj 1 t (by omega) b e.symm; omega
      · exact cQ.p1R s hxA r a b e.symm)
    (fun hh => by
      rcases hmemY _ hh with e | e
      · exact cP.neR1 s hxA 1 (by omega) (by omega) e
      · exact cP.notT s hxA 1 (by omega) (by omega) e)
    (fun hh => by
      rcases hmemY _ hh with e | e
      · exact s.ne_int hyA.1 (by omega) (by omega) e
      · exact hyA.1.1 e)
    (fun hh => by
      rcases hmemY _ hh with e | e
      · exact s.ne_int hxA.1 (by omega) (by omega) e
      · exact hxA.1.1 e)
    (fun hh => by
      rcases hmemY _ hh with e | e
      · exact cQ.neR1 s hyA 1 (by omega) (by omega) e
      · exact cQ.notT s hyA 1 (by omega) (by omega) e)
    (fun w hw => by
      rcases hmemY _ hw with rfl | e
      · exact hyA.2.1
      · exact hyA.1.2 w e)
    (fun w hw => by
      rcases hmemY _ hw with rfl | e
      · exact hxA.2.1
      · exact hxA.1.2 w e)
    (fun z hz => by
      rcases hmem z hz with ⟨t, a, b, rfl⟩ | ⟨t, a, b, rfl⟩ | ⟨r, a, b, rfl⟩
      · intro hh
        rw [← cP.h0] at hh
        have := (cP.ip.adj 0 t (by omega) b).mp hh; omega
      · exact (cQ.hx t (by omega) b).1
      · exact (yR r a b).2)
    (fun z hz => by
      rcases hmem z hz with ⟨t, a, b, rfl⟩ | ⟨t, a, b, rfl⟩ | ⟨r, a, b, rfl⟩
      · exact (cP.hx t (by omega) b).1
      · intro hh
        rw [← cQ.h0] at hh
        have := (cQ.ip.adj 0 t (by omega) b).mp hh; omega
      · exact (xR r a b).2)
    (notall1 x y (p 1) hxA (cP.hx 1 (by omega) (by omega)).2.symm
      (cP.hx 1 (by omega) (by omega)).1 (cP.notT s hxA 1 (by omega) (by omega)))
    (notall1 y x (q 1) hyA (cQ.hx 1 (by omega) (by omega)).2.symm
      (cQ.hx 1 (by omega) (by omega)).1 (cQ.notT s hyA 1 (by omega) (by omega)))
    ⟨p 2, Finset.mem_union_left _ (Finset.mem_union_left _ (mem_IIi le_rfl hm2)),
      (cP.ip.adj 1 2 (by omega) (by omega)).mpr (by omega)⟩
    ⟨q 2, Finset.mem_union_left _ (Finset.mem_union_right _ (mem_IIi le_rfl hn2)),
      (cQ.ip.adj 1 2 (by omega) (by omega)).mpr (by omega)⟩
  rcases hmemY w hwY with rfl | hwT
  · exact hw (R 2) (Finset.mem_union_right _ (mem_IIi le_rfl (by omega)))
      ((s.adjR (by omega) (by omega)).mpr (by omega))
  · exact hw (R L) (Finset.mem_union_right _ (mem_IIi (by omega) le_rfl)) (s.RL.2 w hwT).symm
end S35
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem arr_B1 {x y : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y)
    {p q : ℕ → V} {m n : ℕ} (cP : Cfg3 G T R L x y p m) (cQ : Cfg3 G T R L y x q n)
    (hadj : G.Adj (p 1) (q 1)) :
    G.Adj (q 1) (p 2) ∧ (∀ t, 3 ≤ t → t ≤ m → ¬ G.Adj (q 1) (p t)) ∧ XC G T (p 1) := by
  have hL := s.L4
  obtain ⟨hm2, hmE⟩ := cP.m2 s hyA
  obtain ⟨hn2, hnE⟩ := cQ.m2 s hxA
  have hp1y : G.Adj (p 1) y := by
    have := (cP.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cP.h0] at this
  have hq1x : G.Adj (q 1) x := by
    have := (cQ.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cQ.h0] at this
  have q1P : ∀ t, 0 < t → t ≤ m → q 1 ≠ p t := fun t a b e =>
    (cP.hx t a b).1 (e ▸ hq1x.symm)
  have q1A : ¬ A5 G T R L (q 1) := cQ.nA 1 (by omega) (by omega)
  have q1B : ¬ B5 G T R L (q 1) := cQ.nB 1 (by omega)
  obtain ⟨i, hi1, him, hqi, himax⟩ := exists_max (P := fun t => G.Adj (q 1) (p t)) (i := 1)
    (j := m) ⟨1, le_rfl, by omega, hadj.symm⟩
  have W1 := IP.append (pair2_IP hq1x.symm) (cP.ip.sub i m (by omega) le_rfl)
    (fun a u ha hu => by
      interval_cases a
      · rw [pair2_zero]; exact (cP.hx (i + u) (by omega) (by omega)).2.symm
      · rw [pair2_one]; exact q1P (i + u) (by omega) (by omega))
    (fun a u ha hu => by
      interval_cases a
      · rw [pair2_zero]
        exact iff_of_false (cP.hx (i + u) (by omega) (by omega)).1 (by omega)
      · rw [pair2_one]
        constructor
        · intro hh; by_contra hu0; exact himax (i + u) (by omega) (by omega) hh
        · rintro ⟨-, rfl⟩; exact hqi)
  have hE1 := s.even_AB W1 (by rw [app_le (by omega), pair2_zero]; exact hxA)
    (by rw [app_gt (by omega)]; rw [show i + (1 + (m - i) + 1 - 1 - 1) = m by omega]; exact cP.hB)
    (fun t h1 h2 => by
      by_cases ht1 : t = 1
      · subst ht1; rw [app_le le_rfl, pair2_one]; exact ⟨q1A, q1B⟩
      · rw [app_gt (by omega)]
        exact ⟨cP.nA _ (by omega) (by omega), cP.nB _ (by omega)⟩)
  have hie : Even i := by
    obtain ⟨r, hr⟩ := hE1; obtain ⟨r', hr'⟩ := hmE; exact ⟨r' - r + 1, by omega⟩
  have hi2 : i = 2 := by
    by_contra hne
    have hi4 : 4 ≤ i := by obtain ⟨r, hr⟩ := hie; omega
    have hf3 := IP3 hp1y.symm hadj (cQ.hx 1 (by omega) (by omega)).1
      (fun e => (cQ.hx 1 (by omega) (by omega)).2 e.symm)
    have W2 := IP.append hf3 (cP.ip.sub i m (by omega) le_rfl)
      (fun a u ha hu => by
        interval_cases a
        · simp only [f3_0]; exact (cP.y_ne s hxA hyA hxy (i + u) (by omega) (by omega)).symm
        · simp only [f3_1]
          exact fun e => by have := cP.ip.inj 1 (i + u) (by omega) (by omega) e; omega
        · simp only [f3_2]; exact q1P (i + u) (by omega) (by omega))
      (fun a u ha hu => by
        interval_cases a
        · simp only [f3_0]
          refine iff_of_false (fun hh => ?_) (by omega)
          rw [← cP.h0] at hh
          have := (cP.ip.adj 0 (i + u) (by omega) (by omega)).mp hh; omega
        · simp only [f3_1]
          refine iff_of_false (fun hh => ?_) (by omega)
          have := (cP.ip.adj 1 (i + u) (by omega) (by omega)).mp hh; omega
        · rw [f3_2]
          constructor
          · intro hh; by_contra hu0; exact himax (i + u) (by omega) (by omega) hh
          · rintro ⟨-, rfl⟩; exact hqi)
    have hE2 := s.even_AB W2 (by rw [app_le (by omega)]; simpa using hyA)
      (by rw [app_gt (by omega)]; rw [show i + (2 + (m - i) + 1 - 2 - 1) = m by omega]
          exact cP.hB)
      (fun t h1 h2 => by
        by_cases ht1 : t = 1
        · subst ht1; rw [app_le (by omega)]; simp only [f3_1]
          exact ⟨cP.nA 1 (by omega) (by omega), cP.nB 1 (by omega)⟩
        by_cases ht2 : t = 2
        · subst ht2; rw [app_le le_rfl]; simp only [f3_2]; exact ⟨q1A, q1B⟩
        · rw [app_gt (by omega)]
          exact ⟨cP.nA _ (by omega) (by omega), cP.nB _ (by omega)⟩)
    obtain ⟨r, hr⟩ := hE2; obtain ⟨r', hr'⟩ := hie; obtain ⟨r'', hr''⟩ := hmE
    omega
  subst hi2
  refine ⟨hqi, fun t h1 h2 => himax t (by omega) h2, ?_⟩
  by_contra hN
  have p1T := cP.notT s hxA 1 (by omega) (by omega)
  have p2T := cP.notT s hxA 2 (by omega) hm2
  have hp12 : G.Adj (p 1) (p 2) := (cP.ip.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have hp2N : ¬ XC G T (p 2) := fun hh => by
    have := s.h.cl (p 1) p1T hN y (p 2) hyA.1 hh hp1y hp12
      (fun e => cP.y_ne s hxA hyA hxy 2 (by omega) hm2 e.symm)
    rw [← cP.h0] at this
    have := (cP.ip.adj 0 2 (by omega) hm2).mp this; omega
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have : m = 2 := by obtain ⟨r, hr⟩ := hmE; omega
    subst this; exact hp2N cP.hB.1
  obtain ⟨-, t, htT, ht1, ht2⟩ := s.h.lem33 cP.ip hm4 (by rw [cP.h0]; exact hyA.1) cP.hB.1 hN hp2N
  set F : Finset V := insert y (insert x (insert t ((Finset.Icc 3 m).image p))) with hF
  have hFc : Conn G F :=
    Conn.insert (Conn.insert (Conn.insert (Conn.ip cP.ip le_rfl) t (p m)
      (mem_IIi (by omega) le_rfl) (cP.hB.1.2 t htT).symm) x t (by simp) (hxA.1.2 t htT))
      y t (by simp) (hyA.1.2 t htT)
  have hmem : ∀ w ∈ F, w = y ∨ w = x ∨ w = t ∨ ∃ j, 3 ≤ j ∧ j ≤ m ∧ p j = w := by
    intro w hw
    simp only [hF, Finset.mem_insert] at hw
    rcases hw with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (mem_II.mp h)))
  have p1F : p 1 ∉ F := fun hh => by
    rcases hmem _ hh with e | e | e | ⟨j, a, b, e⟩
    · exact cP.y_ne s hxA hyA hxy 1 (by omega) (by omega) e
    · exact (cP.hx 1 (by omega) (by omega)).2 e
    · exact p1T (e ▸ htT)
    · have := cP.ip.inj 1 j (by omega) b e.symm; omega
  have p2F : p 2 ∉ F := fun hh => by
    rcases hmem _ hh with e | e | e | ⟨j, a, b, e⟩
    · exact cP.y_ne s hxA hyA hxy 2 (by omega) hm2 e
    · exact (cP.hx 2 (by omega) hm2).2 e
    · exact p2T (e ▸ htT)
    · have := cP.ip.inj 2 j hm2 b e.symm; omega
  have q1F : q 1 ∉ F := fun hh => by
    rcases hmem _ hh with e | e | e | ⟨j, a, b, e⟩
    · exact (cQ.hx 1 (by omega) (by omega)).2 e
    · exact cQ.y_ne s hyA hxA hxy.symm 1 (by omega) (by omega) e
    · exact cQ.notT s hyA 1 (by omega) (by omega) (e ▸ htT)
    · exact q1P j (by omega) b e.symm
  refine no_catch3 s.h.f7 (p 1) (p 2) (q 1) hp12 hadj hqi.symm F hFc p1F p2F q1F
    ⟨y, by simp [hF], hp1y⟩
    ⟨p 3, by simp only [hF, Finset.mem_insert]; exact Or.inr (Or.inr (Or.inr (mem_IIi le_rfl
      (by omega)))), (cP.ip.adj 2 3 (by omega) (by omega)).mpr (by omega)⟩
    ⟨x, by simp [hF], hq1x⟩ ?_ y (p 3) ?_ ?_ ?_
  · intro w hw
    have ny2 : ¬ G.Adj (p 2) y := fun hh => by
      rw [← cP.h0] at hh; have := (cP.ip.adj 2 0 hm2 (by omega)).mp hh; omega
    rcases hmem w hw with rfl | rfl | rfl | ⟨j, a, b, rfl⟩
    · exact ⟨fun _ => ⟨ny2, fun hh => (cQ.hx 1 (by omega) (by omega)).1 hh.symm⟩,
        fun hh => absurd hh ny2⟩
    · exact ⟨fun hh => absurd hh.symm (cP.hx 1 (by omega) (by omega)).1,
        fun hh => absurd hh.symm (cP.hx 2 (by omega) hm2).1⟩
    · exact ⟨fun hh => absurd hh.symm ht1, fun hh => absurd hh.symm ht2⟩
    · refine ⟨fun hh => ?_, fun hh => ?_⟩
      · have := (cP.ip.adj 1 j (by omega) b).mp hh; omega
      · have hj : j = 3 := by have := (cP.ip.adj 2 j hm2 b).mp hh; omega
        subst hj
        exact himax 3 (by omega) b
  · intro w hw hh
    rcases hmem w hw with rfl | rfl | rfl | ⟨j, a, b, rfl⟩
    · rfl
    · exact absurd hh.symm (cP.hx 1 (by omega) (by omega)).1
    · exact absurd hh.symm ht1
    · have := (cP.ip.adj 1 j (by omega) b).mp hh; omega
  · intro w hw hh
    rcases hmem w hw with rfl | rfl | rfl | ⟨j, a, b, rfl⟩
    · rw [← cP.h0] at hh; have := (cP.ip.adj 2 0 hm2 (by omega)).mp hh; omega
    · exact absurd hh.symm (cP.hx 2 (by omega) hm2).1
    · exact absurd hh.symm ht2
    · have hj : j = 3 := by have := (cP.ip.adj 2 j hm2 b).mp hh; omega
      subst hj; rfl
  · intro hh
    rw [← cP.h0] at hh
    have := (cP.ip.adj 0 3 (by omega) (by omega)).mp hh; omega
end S35
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
theorem tri3 {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∀ i j : Fin 3, i ≠ j → G.Adj (![x, y, z] i) (![x, y, z] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hxy.symm, hxz.symm, hyz.symm]
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem AR {u : V} (hu : A5 G T R L u) (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ L) :
    u ≠ R r ∧ ¬ G.Adj u (R r) := by
  by_cases hr : r = L
  · subst hr; exact ⟨s.AB_ne hu s.BL, s.AB hu s.BL⟩
  · exact ⟨s.ne_int hu.1 (by omega) (by omega), hu.2.2 r h1 (by omega)⟩
theorem arr_caseB {x y : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y)
    {p q : ℕ → V} {m n : ℕ} (cP : Cfg3 G T R L x y p m) (cQ : Cfg3 G T R L y x q n)
    (hadj : G.Adj (p 1) (q 1)) : False := by
  have hL := s.L4
  obtain ⟨hm2, hmE⟩ := cP.m2 s hyA
  obtain ⟨hn2, hnE⟩ := cQ.m2 s hxA
  have r1T := s.int 1 (by omega) (by omega)
  obtain ⟨hq1p2, -, hp1N⟩ := s.arr_B1 hxA hyA hxy cP cQ hadj
  obtain ⟨-, -, hq1N⟩ := s.arr_B1 hyA hxA hxy.symm cQ cP hadj.symm
  have hp1y : G.Adj (p 1) y := by
    have := (cP.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cP.h0] at this
  have hq1x : G.Adj (q 1) x := by
    have := (cQ.ip.adj 1 0 (by omega) (by omega)).mpr (by omega); rwa [cQ.h0] at this
  have p1anti : ∀ r, 0 < r → r < L → ¬ G.Adj (p 1) (R r) := fun r a b hh =>
    (cP.hx 1 (by omega) (by omega)).1 (s.oneA hp1N (cP.nA 1 (by omega) (by omega))
      (cP.nB 1 (by omega)) ⟨r, a, b, hh⟩ hxA (cP.hx 1 (by omega) (by omega)).2.symm).symm
  have q1anti : ∀ r, 0 < r → r < L → ¬ G.Adj (q 1) (R r) := fun r a b hh =>
    (cQ.hx 1 (by omega) (by omega)).1 (s.oneA hq1N (cQ.nA 1 (by omega) (by omega))
      (cQ.nB 1 (by omega)) ⟨r, a, b, hh⟩ hyA (cQ.hx 1 (by omega) (by omega)).2.symm).symm
  set F : Finset V := insert (q 1) ((Finset.Icc 2 L).image R ∪ (Finset.Icc 1 m).image p) with hF
  have hFc : Conn G F := Conn.insert (Conn.union (Conn.ip s.ip le_rfl) (Conn.ip cP.ip le_rfl)
    (R L) (p m) (mem_IIi (by omega) le_rfl) (mem_IIi (by omega) le_rfl)
    (s.B_eq_or_adj s.BL cP.hB)) (q 1) (p 1)
    (Finset.mem_union_right _ (mem_IIi le_rfl (by omega))) hadj.symm
  have hmem : ∀ w ∈ F, w = q 1 ∨ (∃ r, 2 ≤ r ∧ r ≤ L ∧ R r = w) ∨
      (∃ t, 1 ≤ t ∧ t ≤ m ∧ p t = w) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact Or.inl h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inr (Or.inl (mem_II.mp h))
      · exact Or.inr (Or.inr (mem_II.mp h))
  have nx : ∀ w ∈ F, G.Adj x w → w = q 1 := by
    intro w hw hh
    rcases hmem w hw with e | ⟨r, a, b, rfl⟩ | ⟨t, a, b, rfl⟩
    · exact e
    · exact absurd hh (s.AR hxA r a b).2
    · exact absurd hh (cP.hx t (by omega) b).1
  have ny : ∀ w ∈ F, G.Adj y w → w = p 1 := by
    intro w hw hh
    rcases hmem w hw with rfl | ⟨r, a, b, rfl⟩ | ⟨t, a, b, rfl⟩
    · exact absurd hh (cQ.hx 1 (by omega) (by omega)).1
    · exact absurd hh (s.AR hyA r a b).2
    · rw [← cP.h0] at hh
      have := (cP.ip.adj 0 t (by omega) b).mp hh
      rw [show t = 1 by omega]
  have hp1q1 : p 1 ≠ q 1 := hadj.ne
  have r1F : R 1 ∉ F := fun hh => by
    rcases hmem _ hh with e | ⟨r, a, b, e⟩ | ⟨t, a, b, e⟩
    · exact (cQ.hx 1 (by omega) (by omega)).1 (e ▸ hyA.2.1)
    · have := s.injR (by omega) (by omega) e; omega
    · exact cP.neR1 s hxA t (by omega) b e
  have xF : x ∉ F := fun hh => by
    rcases hmem _ hh with e | ⟨r, a, b, e⟩ | ⟨t, a, b, e⟩
    · exact cQ.y_ne s hyA hxA hxy.symm 1 (by omega) (by omega) e.symm
    · exact (s.AR hxA r a b).1 e.symm
    · exact (cP.hx t (by omega) b).2 e
  have yF : y ∉ F := fun hh => by
    rcases hmem _ hh with e | ⟨r, a, b, e⟩ | ⟨t, a, b, e⟩
    · exact (cQ.hx 1 (by omega) (by omega)).2 e.symm
    · exact (s.AR hyA r a b).1 e.symm
    · exact cP.y_ne s hxA hyA hxy t (by omega) b e
  have xy : G.Adj x y := s.Acl hxA hyA hxy
  have ha := tri3 hxA.2.1.symm hyA.2.1.symm xy
  have mR2 : R 2 ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_IIi le_rfl (by omega)))
  have mq1 : q 1 ∈ F := Finset.mem_insert_self _ _
  have mp1 : p 1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_IIi le_rfl (by omega)))
  rcases crst_17_1 G s.h.f7 ![R 1, x, y] ha (F : Set V) (isConnectedSet_of_conn hFc)
    (fun i => by fin_cases i <;> simpa) (fun i => by
      fin_cases i
      · exact ⟨R 2, Finset.mem_coe.mpr mR2, (s.adjR (by omega) (by omega)).mpr (by omega)⟩
      · exact ⟨q 1, Finset.mem_coe.mpr mq1, hq1x.symm⟩
      · exact ⟨p 1, Finset.mem_coe.mpr mp1, hp1y.symm⟩) with
    ⟨b, hbF, hbt, hbadj⟩ | ⟨f, hf, i, j, hij, hfi, hfj⟩
  · have hb1 : b 1 = q 1 := nx (b 1) (by simpa using hbF 1) (by simpa using (hbadj 1 1).mpr rfl)
    have hb2 : b 2 = p 1 := ny (b 2) (by simpa using hbF 2) (by simpa using (hbadj 2 2).mpr rfl)
    have h01 : G.Adj (b 0) (q 1) := hb1 ▸ hbt 0 1 (by decide)
    have h02 : G.Adj (b 0) (p 1) := hb2 ▸ hbt 0 2 (by decide)
    have hr0 : G.Adj (R 1) (b 0) := by simpa using (hbadj 0 0).mpr rfl
    have hb0 : b 0 = p 2 := by
      rcases hmem (b 0) (by simpa using hbF 0) with e | ⟨r, a, c, e⟩ | ⟨t, a, c, e⟩
      · exact absurd (e ▸ h01) (SimpleGraph.irrefl G)
      · rw [← e] at h02 hr0
        by_cases hrL : r = L
        · subst hrL; have := (s.adjR (by omega) le_rfl).mp hr0; omega
        · exact absurd h02.symm (p1anti r (by omega) (by omega))
      · rw [← e] at h02
        have := (cP.ip.adj t 1 c (by omega)).mp h02
        rw [← e, show t = 2 by omega]
    rw [hb0] at hr0
    have p2T := cP.notT s hxA 2 (by omega) hm2
    have p2N : ¬ XC G T (p 2) := fun hh => (cP.hx 2 (by omega) hm2).1
      (s.h.cl (R 1) r1T.1 r1T.2 x (p 2) hxA.1 hh hxA.2.1.symm hr0 (cP.hx 2 (by omega) hm2).2.symm)
    have hm4 : 4 ≤ m := by
      by_contra hlt
      have : m = 2 := by obtain ⟨r, hr⟩ := hmE; omega
      subst this; exact p2N cP.hB.1
    obtain ⟨ℓ, σ, hσ, hσ0, hσl, hl, hσT⟩ := s.h.antipath p2T p2N r1T.1 r1T.2
      (cP.neR1 s hxA 2 (by omega) hm2) hr0.symm
    have hcne : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Gᶜ.Adj u v := fun u v h1 h2 =>
      (SimpleGraph.compl_adj G u v).mpr ⟨h1, h2⟩
    have hpm2 : p m ≠ p 2 := fun e => by have := cP.ip.inj m 2 le_rfl hm2 e; omega
    have hpmR1 : Gᶜ.Adj (p m) (R 1) := hcne _ _ (s.ne_int cP.hB.1 (i := 1) (by omega) (by omega))
      (fun hh => cP.hB.2.2 1 le_rfl (by omega) hh)
    have H1 := IHole.apex hσ hl (p m) (fun t ht e => by
        by_cases h0 : t = 0
        · subst h0; rw [hσ0] at e; exact hpm2 e
        by_cases hlt : t = ℓ
        · subst hlt; rw [hσl] at e; exact s.ne_int cP.hB.1 (by omega) (by omega) e
        · exact cP.hB.1.1 (e ▸ hσT t (by omega) (by omega)))
      (by rw [hσ0]; exact hcne _ _ hpm2 (fun hh => by
        have := (cP.ip.adj m 2 le_rfl hm2).mp hh; omega))
      (by rw [hσl]; exact hpmR1)
      (fun t h1 h2 hh => hh.2 (cP.hB.1.2 _ (hσT t h1 h2)))
    have hp1x : Gᶜ.Adj (p 1) x := hcne _ _ (cP.hx 1 (by omega) (by omega)).2
      (fun hh => (cP.hx 1 (by omega) (by omega)).1 hh.symm)
    have H2 := hole_of_append hσ (pair2_IP hp1x) (fun i j hi hj e => by
        interval_cases j
        · rw [pair2_zero] at e
          by_cases h0 : i = 0
          · subst h0; rw [hσ0] at e; have := cP.ip.inj 2 1 hm2 (by omega) e; omega
          by_cases hlt : i = ℓ
          · subst hlt; rw [hσl] at e; exact cP.neR1 s hxA 1 (by omega) (by omega) e.symm
          · exact cP.notT s hxA 1 (by omega) (by omega) (e ▸ hσT i (by omega) (by omega))
        · rw [pair2_one] at e
          by_cases h0 : i = 0
          · subst h0; rw [hσ0] at e; exact (cP.hx 2 (by omega) hm2).2 e
          by_cases hlt : i = ℓ
          · subst hlt; rw [hσl] at e; exact s.ne_int hxA.1 (by omega) (by omega) e.symm
          · exact hxA.1.1 (e ▸ hσT i (by omega) (by omega))) (fun i j hi hj => by
        interval_cases j
        · rw [pair2_zero]
          by_cases h0 : i = 0
          · subst h0; rw [hσ0]
            exact iff_of_false (fun hh => hh.2 ((cP.ip.adj 2 1 hm2 (by omega)).mpr (by omega)))
              (by omega)
          by_cases hlt : i = ℓ
          · subst hlt; rw [hσl]
            exact iff_of_true (hcne _ _ (cP.neR1 s hxA 1 (by omega) (by omega)).symm
              (fun hh => p1anti 1 (by omega) (by omega) hh.symm)) (Or.inl ⟨rfl, rfl⟩)
          · exact iff_of_false (fun hh => hh.2 (hp1N.2 _ (hσT i (by omega) (by omega))).symm)
              (by omega)
        · rw [pair2_one]
          by_cases h0 : i = 0
          · subst h0; rw [hσ0]
            exact iff_of_true (hcne _ _ (cP.hx 2 (by omega) hm2).2
              (fun hh => (cP.hx 2 (by omega) hm2).1 hh.symm)) (Or.inr ⟨rfl, rfl⟩)
          by_cases hlt : i = ℓ
          · subst hlt; rw [hσl]
            exact iff_of_false (fun hh => hh.2 hxA.2.1.symm) (by omega)
          · exact iff_of_false (fun hh => hh.2 (hxA.1.2 _ (hσT i (by omega) (by omega))).symm)
              (by omega)) (by omega)
    obtain ⟨r1, hr1⟩ := H1.even s.h.bergec.1
    obtain ⟨r2, hr2⟩ := H2.even s.h.bergec.1
    omega
  · have hf' : f ∈ F := by simpa using hf
    have k01 : G.Adj f (R 1) → G.Adj f x → False := fun h1 h2 => by
      have e := nx f hf' h2.symm; subst e; exact q1anti 1 (by omega) (by omega) h1
    have k02 : G.Adj f (R 1) → G.Adj f y → False := fun h1 h2 => by
      have e := ny f hf' h2.symm; subst e; exact p1anti 1 (by omega) (by omega) h1
    have k12 : G.Adj f x → G.Adj f y → False := fun h1 h2 =>
      hp1q1 ((ny f hf' h2.symm).symm.trans (nx f hf' h1.symm))
    fin_cases i <;> fin_cases j <;> simp at hij hfi hfj <;>
      first
      | exact k01 hfi hfj
      | exact k01 hfj hfi
      | exact k02 hfi hfj
      | exact k02 hfj hfi
      | exact k12 hfi hfj
      | exact k12 hfj hfi
theorem arr_asymm {x y : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hxy : x ≠ y)
    (h1 : Arr G T R L x y) (h2 : Arr G T R L y x) : False := by
  obtain ⟨m, p, cP⟩ := s.clean hxA hyA hxy h1
  obtain ⟨n, q, cQ⟩ := s.clean hyA hxA hxy.symm h2
  by_cases hadj : G.Adj (p 1) (q 1)
  · exact s.arr_caseB hxA hyA hxy cP cQ hadj
  · exact s.arr_caseA hxA hyA hxy cP cQ hadj
end S35
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
namespace S35
variable {R : ℕ → V} {L : ℕ} (s : S35 G T R L)
include s
theorem arr_trans {x y z : V} (hxA : A5 G T R L x) (hyA : A5 G T R L y) (hzA : A5 G T R L z)
    (hxy : x ≠ y) (hxz : x ≠ z) (h1 : Arr G T R L x y) (h2 : Arr G T R L y z) :
    Arr G T R L x z := by
  obtain ⟨n, q, hq, hq0, hqB, hqy⟩ := h2
  have hxq : ∀ t, 0 < t → t ≤ n → q t ≠ x := fun t a b e =>
    (hqy t a b).1 (e ▸ s.Acl hyA hxA hxy.symm)
  by_cases hadj : ∃ t, 0 < t ∧ t ≤ n ∧ G.Adj x (q t)
  · exfalso
    obtain ⟨t0, a0, b0, c0⟩ := hadj
    obtain ⟨i, hi1, hin, hxi, himax⟩ := exists_max (P := fun t => G.Adj x (q t)) (i := 1) (j := n)
      ⟨t0, a0, b0, c0⟩
    have W := IP.append (IP.single G x) (hq.sub i n hin le_rfl)
      (fun a u ha hu e => hxq (i + u) (by omega) (by omega) e.symm) (fun a u ha hu => by
        have : a = 0 := by omega
        subst this
        constructor
        · intro hh; by_contra hu0; exact himax (i + u) (by omega) (by omega) hh
        · rintro ⟨-, rfl⟩; exact hxi)
    refine s.arr_asymm hxA hyA hxy h1 ⟨0 + (n - i) + 1, _, W, by rw [app_le le_rfl], ?_, ?_⟩
    · rw [app_gt (by omega), show i + (0 + (n - i) + 1 - 0 - 1) = n by omega]; exact hqB
    · intro t a b
      rw [app_gt (by omega)]
      exact hqy (i + (t - 0 - 1)) (by omega) (by omega)
  · push Not at hadj
    exact ⟨n, q, hq, hq0, hqB, fun t a b => ⟨hadj t a b, hxq t a b⟩⟩
theorem exists_sink : ∃ a, A5 G T R L a ∧ ∀ a', A5 G T R L a' → a' ≠ a → ¬ Arr G T R L a a' := by
  classical
  set A : Finset V := Finset.univ.filter (fun v => A5 G T R L v) with hA
  have hmA : ∀ v, v ∈ A ↔ A5 G T R L v := fun v => by simp [hA]
  set out : V → Finset V := fun a => A.filter (fun a' => a' ≠ a ∧ Arr G T R L a a') with hout
  have hmout : ∀ a a', a' ∈ out a ↔ A5 G T R L a' ∧ a' ≠ a ∧ Arr G T R L a a' := by
    intro a a'; simp [hout, hmA]
  obtain ⟨a, haA, hmin⟩ := Finset.exists_min_image A (fun a => (out a).card)
    ⟨R 0, (hmA _).mpr s.A0⟩
  refine ⟨a, (hmA a).mp haA, fun a' ha' hne harr => ?_⟩
  have hsub : out a' ⊆ (out a).erase a' := by
    intro z hz
    obtain ⟨hzA, hza', harr'⟩ := (hmout a' z).mp hz
    have hza : z ≠ a := fun e => by
      subst e; exact s.arr_asymm ((hmA _).mp haA) ha' hne.symm harr harr'
    exact Finset.mem_erase.mpr ⟨hza', (hmout a z).mpr ⟨hzA, hza,
      s.arr_trans ((hmA _).mp haA) ha' hzA hne.symm hza.symm harr harr'⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 : a' ∈ out a := (hmout a a').mpr ⟨ha', hne, harr⟩
  rw [Finset.card_erase_of_mem h2] at h1
  have h3 := hmin a' ((hmA _).mpr ha')
  have h4 : 0 < (out a).card := Finset.card_pos.mpr ⟨a', h2⟩
  omega
theorem even_pair : ∃ x y, IsEvenPair G x y := by
  have hL := s.L4
  obtain ⟨a, haA, ha⟩ := s.exists_sink
  obtain ⟨b, hbB', hb⟩ := s.rev.exists_sink
  have hbB : B5 G T R L b := (s.revA b).mp hbB'
  refine ⟨a, b, evenPair_of_IP (s.AB_ne haA hbB) (s.AB haA hbB) fun k q hq hq0 hqk => ?_⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    exact s.AB_ne haA hbB (hq0.symm.trans hqk)
  refine s.even_AB hq (hq0 ▸ haA) (hqk ▸ hbB) fun t h1 h2 => ⟨fun htA => ?_, fun htB => ?_⟩
  · have hne : q t ≠ a := fun e => by
      have := hq.inj t 0 (by omega) (by omega) (e.trans hq0.symm)
      omega
    refine ha (q t) htA hne ⟨k - t, fun u => q (t + u), hq.sub t k (by omega) le_rfl, by simp, ?_, ?_⟩
    · show B5 G T R L (q (t + (k - t))); rw [show t + (k - t) = k by omega, hqk]; exact hbB
    · intro u a1 a2
      refine ⟨fun hh => ?_, fun e => ?_⟩
      · rw [← hq0] at hh
        have := (hq.adj 0 (t + u) (by omega) (by omega)).mp hh; omega
      · have := hq.inj (t + u) 0 (by omega) (by omega) (e.trans hq0.symm); omega
  · have hne : q t ≠ b := fun e => by
      have := hq.inj t k (by omega) le_rfl (e.trans hqk.symm)
      omega
    refine hb (q t) ((s.revA _).mpr htB) hne ⟨t, fun u => q (t - u), ?_, by simp, ?_, ?_⟩
    · exact ⟨fun i j hi hj e => by have := hq.inj (t - i) (t - j) (by omega) (by omega) e; omega,
        fun i j hi hj => by rw [hq.adj (t - i) (t - j) (by omega) (by omega)]; omega⟩
    · show B5 G T (fun t => R (L - t)) L (q (t - t))
      rw [s.revB, Nat.sub_self, hq0]; exact haA
    · intro u a1 a2
      refine ⟨fun hh => ?_, fun e => ?_⟩
      · rw [← hqk] at hh
        have := (hq.adj k (t - u) le_rfl (by omega)).mp hh; omega
      · have := hq.inj (t - u) k (by omega) le_rfl (e.trans hqk.symm); omega
end S35
namespace Ctx
theorem case35' (h : Ctx G T) (hex : ∃ p k, Outer G T p k)
    (hev : ∀ p k, Outer G T p k → Even k) : ∃ x y, IsEvenPair G x y := by
  classical
  have hex' : ∃ k, ∃ p, Outer G T p k := by
    obtain ⟨p, k, hp⟩ := hex; exact ⟨k, p, hp⟩
  obtain ⟨R, hR⟩ := Nat.find_spec hex'
  have s : S35 G T R (Nat.find hex') := ⟨h, hev, hR, fun p n hp => Nat.find_min' hex' ⟨p, hp⟩⟩
  exact s.even_pair
end Ctx
end SPGT.EP

set_option autoImplicit false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Ctx
variable {G : SimpleGraph V} {T : Finset V}
theorem case35 (h : Ctx G T) (hex : ∃ p k, Outer G T p k)
    (hev : ∀ p k, Outer G T p k → Even k) : ∃ x y, IsEvenPair G x y := h.case35' hex hev
end Ctx
end SPGT.EP

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SPGT.EP
open StrongPerfectGraph.Main SPGT.RR
universe u
def Out {V : Type*} (G : SimpleGraph V) : Prop :=
  AdmitsStarCutset G ∨ (∃ x y, IsEvenPair G x y) ∨ (∃ x y, IsDominantPair G x y) ∨ G = ⊤
theorem IP_even_of_evenPair {V : Type*} {G : SimpleGraph V} {x y : V} (h : IsEvenPair G x y)
    {k : ℕ} {p : ℕ → V} (hp : IP G p k) (h0 : p 0 = x) (hk : p k = y) : Even k := by
  have := h.2.2 _ (isInducedPath_of_IP hp) (by rw [head_range_map, h0])
    (by rw [last_range_map, hk])
  simpa using this
theorem lift_out {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    (hcov : ∀ v, v ∈ T ∨ XC G T v)
    (hnc : ∃ x y, XC G T x ∧ XC G T y ∧ x ≠ y ∧ ¬ G.Adj x y)
    (hout : Out (G.induce {v | XC G T v})) : Out G := by
  classical
  set S : Set V := {v | XC G T v} with hS
  have hTS : ∀ t ∈ T, t ∉ S := fun t ht hs => hs.1 ht
  rcases hout with ⟨C', ⟨c, hc, hcadj⟩, hnconn⟩ | ⟨x', y', hxy, hn, hev⟩ |
    ⟨x', y', hxy, hn, hdom⟩ | htop
  · left
    refine ⟨Subtype.val '' C' ∪ (T : Set V), ⟨c.1, Or.inl ⟨c, hc, rfl⟩, ?_⟩, fun hconn => ?_⟩
    · rintro x (⟨x', hx', rfl⟩ | hxT) hxc
      · exact hcadj x' hx' (fun e => hxc (congrArg Subtype.val e))
      · exact c.2.2 x hxT
    · apply hnconn
      intro u hu v hv
      have hmem : ∀ w : S, w ∈ C'ᶜ → w.1 ∈ (Subtype.val '' C' ∪ (T : Set V))ᶜ := by
        intro w hw hw'
        rcases hw' with ⟨w', hw', he⟩ | hwT
        · exact hw (Subtype.ext he ▸ hw')
        · exact w.2.1 hwT
      have hr := hconn u.1 (hmem u hu) v.1 (hmem v hv)
      have hcS : ∀ x : V, x ∈ (Subtype.val '' C' ∪ (T : Set V))ᶜ → x ∈ S := by
        intro x hx
        rcases hcov x with hxT | hxN
        · exact absurd (Or.inr hxT) hx
        · exact hxN
      have hcC : ∀ (x : V) (hx : x ∈ (Subtype.val '' C' ∪ (T : Set V))ᶜ),
          (⟨x, hcS x hx⟩ : S) ∈ C'ᶜ := by
        intro x hx hxC
        exact hx (Or.inl ⟨_, hxC, rfl⟩)
      let φ : G.induce (Subtype.val '' C' ∪ (T : Set V))ᶜ →g (G.induce S).induce C'ᶜ :=
        ⟨fun x => ⟨⟨x.1, hcS x.1 x.2⟩, hcC x.1 x.2⟩, fun {a b} hab => hab⟩
      exact hr.map φ
  · right; left
    refine ⟨x'.1, y'.1, evenPair_of_IP (fun e => hxy (Subtype.ext e)) hn ?_⟩
    intro k p hp h0 hk
    by_cases hT : ∃ t, t ≤ k ∧ p t ∈ T
    · obtain ⟨t, htk, htT⟩ := hT
      have ht0 : t ≠ 0 := by rintro rfl; rw [h0] at htT; exact x'.2.1 htT
      have h1 := (hp.adj 0 t (Nat.zero_le _) htk).mp (by rw [h0]; exact x'.2.2 _ htT)
      have h2 := (hp.adj k t le_rfl htk).mp (by rw [hk]; exact y'.2.2 _ htT)
      have : k = 2 := by omega
      subst this; exact ⟨1, rfl⟩
    · push Not at hT
      have hpS : ∀ t, t ≤ k → p t ∈ S := by
        intro t ht
        rcases hcov (p t) with h' | h'
        · exact absurd h' (hT t ht)
        · exact h'
      let p' : ℕ → S := fun t => if h : p t ∈ S then ⟨p t, h⟩ else x'
      have hp' : ∀ t, t ≤ k → (p' t).1 = p t := by
        intro t ht; simp only [p', dif_pos (hpS t ht)]
      have hip : IP (G.induce S) p' k := by
        refine ⟨fun i j hi hj e => hp.inj i j hi hj ?_, fun i j hi hj => ?_⟩
        · rw [← hp' i hi, ← hp' j hj, e]
        · show G.Adj (p' i).1 (p' j).1 ↔ _
          rw [hp' i hi, hp' j hj]; exact hp.adj i j hi hj
      exact IP_even_of_evenPair ⟨hxy, hn, hev⟩ hip (Subtype.ext (by rw [hp' 0 (Nat.zero_le _), h0]))
        (Subtype.ext (by rw [hp' k le_rfl, hk]))
  · right; right; left
    refine ⟨x'.1, y'.1, fun e => hxy (Subtype.ext e), hn, fun v hvx hvy => ?_⟩
    rcases hcov v with hvT | hvN
    · exact Or.inl (x'.2.2 v hvT).symm
    · exact hdom ⟨v, hvN⟩ (fun e => hvx (congrArg Subtype.val e))
        (fun e => hvy (congrArg Subtype.val e))
  · exfalso
    obtain ⟨x, y, hx, hy, hxy, hn⟩ := hnc
    have : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [htop]; exact fun e => hxy (congrArg Subtype.val e)
    exact hn this
theorem main_ind (hK : ∀ (W : Type u) [Fintype W] [DecidableEq W], K157 W) :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = n → F7 G → F7 Gᶜ → Out G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G hn h1 h2
  classical
  by_cases hconn : ∃ x y, ¬ G.Reachable x y
  · obtain ⟨x, y, hxy⟩ := hconn
    exact Or.inr (Or.inl ⟨x, y, evenPair_of_not_reachable hxy⟩)
  push Not at hconn
  by_cases htop : G = ⊤
  · exact Or.inr (Or.inr (Or.inr htop))
  have hne : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hh
    push Not at hh
    apply htop
    ext a b
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h => h.ne, fun h => hh a b h⟩
  obtain ⟨x, y, hxy, hnxy⟩ := hne
  have hr : (Hgraph G Finset.univ).Reachable x y :=
    (hconn x y).map ⟨id, fun {a b} h =>
      (show (Hgraph G Finset.univ).Adj a b from ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩)⟩
  obtain ⟨ℓ, q, hq, hq0, hql, -⟩ :=
    exists_induced_path G Finset.univ (Finset.mem_univ x) (Finset.mem_univ y) hr
  have hl : 2 ≤ ℓ := by
    by_contra hlt
    interval_cases ℓ
    · exact hxy (hq0.symm.trans hql)
    · exact hnxy (by rw [← hq0, ← hql]; exact (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
  set Cand : Finset (Finset V) := Finset.univ.filter (fun T : Finset V => AC G T ∧
    ∃ a b, XC G T a ∧ XC G T b ∧ a ≠ b ∧ ¬ G.Adj a b) with hCand
  have hT0 : ({q 1} : Finset V) ∈ Cand := by
    rw [hCand, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, AC.of_subsingleton G (q 1), q 0, q 2, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun h => ?_, fun t ht => ?_⟩
      · have := hq.inj 0 1 (by omega) (by omega) (Finset.mem_singleton.mp h); omega
      · rw [Finset.mem_singleton.mp ht]; exact (hq.adj 0 1 (by omega) (by omega)).mpr (by omega)
    · refine ⟨fun h => ?_, fun t ht => ?_⟩
      · have := hq.inj 2 1 (by omega) (by omega) (Finset.mem_singleton.mp h); omega
      · rw [Finset.mem_singleton.mp ht]; exact (hq.adj 2 1 (by omega) (by omega)).mpr (by omega)
    · exact fun e => by have := hq.inj 0 2 (by omega) (by omega) e; omega
    · exact fun hh => by have := (hq.adj 0 2 (by omega) (by omega)).mp hh; omega
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image Cand Finset.card ⟨_, hT0⟩
  rw [hCand, Finset.mem_filter] at hTC
  obtain ⟨-, hTac, hTnc⟩ := hTC
  have hctx : Ctx G T := by
    refine ⟨hK V, h1, h2, hTac, hTnc, ?_⟩
    intro v hvT hvN a b ha hb hva hvb hab
    by_contra hnab
    have hvt : ∃ t ∈ T, Gᶜ.Adj v t := by
      by_contra hno
      push Not at hno
      apply hvN
      refine ⟨hvT, fun t ht => ?_⟩
      by_contra hh
      exact hno t ht ((SimpleGraph.compl_adj G v t).mpr ⟨fun e => hvT (e ▸ ht), hh⟩)
    obtain ⟨t, ht, hvt⟩ := hvt
    have hmem : insert v T ∈ Cand := by
      rw [hCand, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, AC_of_conn (Finset.insert_nonempty v T)
        ((conn_of_AC hTac).insert v t ht hvt), a, b, ?_, ?_, hab, hnab⟩
      · refine ⟨fun h => ?_, fun t' ht' => ?_⟩
        · rcases Finset.mem_insert.mp h with h | h
          · exact hvN (h ▸ ha)
          · exact ha.1 h
        · rcases Finset.mem_insert.mp ht' with h | h
          · rw [h]; exact hva.symm
          · exact ha.2 t' h
      · refine ⟨fun h => ?_, fun t' ht' => ?_⟩
        · rcases Finset.mem_insert.mp h with h | h
          · exact hvN (h ▸ hb)
          · exact hb.1 h
        · rcases Finset.mem_insert.mp ht' with h | h
          · rw [h]; exact hvb.symm
          · exact hb.2 t' h
    have := hTmax _ hmem
    rw [Finset.card_insert_of_notMem hvT] at this
    omega
  by_cases hex : ∃ p k, Outer G T p k
  · by_cases hodd : ∃ p k, Outer G T p k ∧ Odd k
    · rcases hctx.case34 hodd with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · push Not at hodd
      exact Or.inr (Or.inl (hctx.case35 hex (fun p k hp =>
        Nat.not_odd_iff_even.mp (hodd p k hp))))
  · push Not at hex
    by_cases hv : ∃ v, v ∉ T ∧ ¬ XC G T v
    · obtain ⟨v, hvT, hvN⟩ := hv
      exact Or.inl (hctx.case31 hex v hvT hvN)
    · push Not at hv
      have hcov : ∀ v, v ∈ T ∨ XC G T v := by
        intro v
        by_cases hvT : v ∈ T
        · exact Or.inl hvT
        · exact Or.inr (hv v hvT)
      obtain ⟨t, ht⟩ := hTac.1
      have hlt : Fintype.card {v // v ∈ ({v | XC G T v} : Set V)} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := t) (fun h => h.1 ht)
      exact lift_out hcov hTnc (ih _ hlt (G.induce {v | XC G T v}) rfl
        (F7.induce _ h1) (F7.induce_compl _ h2))
theorem impoverished {V : Type u} [Fintype V] [DecidableEq V]
    (hK : ∀ (W : Type u) [Fintype W] [DecidableEq W], K157 W) (G : SimpleGraph V) (h1 : F7 G)
    (h2 : F7 Gᶜ) : AdmitsStarCutset G ∨ (∃ x y, IsEvenPair G x y) ∨ (∃ x y, IsDominantPair G x y) ∨
      G = ⊤ :=
  main_ind hK _ G rfl h1 h2
end SPGT.EP


