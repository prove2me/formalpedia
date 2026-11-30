-- Prove2me | solution 1 for HypRecov.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:58.632379+00:00
-- url     : https://prove2.me/submissions/6533e2f9-ff95-41fd-aecf-80c095f18992

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_90.hex_7a.Def_HypRecov_IsCompOf
import Definitions.hex_c2.hex_7f.Def_HypRecov_auxGraph

open HypRecov

namespace HypRecov.FG

theorem reach_induce_of_walk {V : Type*} (G : SimpleGraph V) (s : Set V)
    (hs : ∀ u v, G.Adj u v → u ∈ s → v ∈ s) {u v : V} (p : G.Walk u v) (hu : u ∈ s)
    (hv : v ∈ s) : (G.induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rename_i a b c
    have hb : b ∈ s := hs _ _ h hu
    have hadj : (G.induce s).Adj ⟨a, hu⟩ ⟨b, hb⟩ := by simpa using h
    exact hadj.reachable.trans (ih hb hv)

theorem exists_cross {V : Type*} (G : SimpleGraph V) (S : V → Prop) {u v : V}
    (h : G.Reachable u v) (hu : S u) (hv : ¬ S v) : ∃ x y, G.Adj x y ∧ S x ∧ ¬ S y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd hu hv
  | cons h p ih =>
    rename_i a b c
    by_cases hb : S b
    · exact ih hb hv
    · exact ⟨a, b, h, hu, hb⟩

variable {n : ℕ}

theorem codeg_pos {J : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n}
    (hx : x ∈ e) (hy : y ∈ e) : 1 ≤ codeg J x y :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hx, hy⟩⟩

theorem codeg_comm (J : Finset (Finset (Fin n))) (x y : Fin n) : codeg J x y = codeg J y x := by
  unfold codeg; simp only [and_comm]

theorem avail_symm {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {x y : Fin n}
    (h : avail J P₀ M x y) : avail J P₀ M y x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [codeg_comm] at h3 h4
  exact ⟨Ne.symm h1, Ne.symm h2, h3, h4⟩

theorem mem_known {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e : Finset (Fin n)} {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e) (h : avail J P₀ M x y) :
    x ∈ knownMembers J P₀ M e := by
  simp only [knownMembers, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx, y, hy, h⟩

theorem blockGraph_mono {J : Finset (Finset (Fin n))} {P₀ P : Fin n → Fin n}
    (hco : Coarsens P₀ P) {a w : Fin n} (h : (blockGraph J P₀).Adj a w) :
    (blockGraph J P).Adj a w := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, h2.elim (fun h => Or.inl (hco a w h)) Or.inr⟩

/-- Every genuine edge touching a component `L` of `G − R` lies in `L ∪ R`. -/
theorem mem_of_edge {J : Finset (Finset (Fin n))} {P : Fin n → Fin n} {R L : Finset (Fin n)}
    (hL : IsCompOf (blockGraph J P) R L) {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n}
    (hx : x ∈ e) (hxL : x ∈ L) (hy : y ∈ e) : y ∈ L ∨ y ∈ R := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inl hxL
  · exact hL.2.2 x hxL y ⟨hxy, Or.inr (codeg_pos he hx hy)⟩

/-- A pair separated in `A_Q` with an endpoint in `L` is a cross-block low pair. -/
theorem key_pair {J : Finset (Finset (Fin n))} {P₀ P : Fin n → Fin n} {M : ℕ}
    {L Q : Finset (Fin n)} (hco : Coarsens P₀ P) {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q)
    (hxy : x ∈ L ∨ y ∈ L) (hn : ¬ (auxGraph J P M L Q).Reachable x y) :
    x ≠ y ∧ P x ≠ P y ∧ P₀ x ≠ P₀ y ∧ codeg J x y < M := by
  have hne : x ≠ y := by rintro rfl; exact hn (SimpleGraph.Reachable.refl _)
  have hP : P x ≠ P y := fun h => hn (SimpleGraph.Adj.reachable ⟨hne, hx, hy, Or.inl h⟩)
  have hM : codeg J x y < M := by
    by_contra h
    exact hn (SimpleGraph.Adj.reachable ⟨hne, hx, hy, Or.inr ⟨hxy, not_lt.mp h⟩⟩)
  exact ⟨hne, hP, fun h => hP (hco x y h), hM⟩

/-- Exclusion from the envelope by a known member `p` with a cross-base low or zero pair. -/
theorem not_mem_envelope {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e : Finset (Fin n)} {p w : Fin n} (hp : p ∈ knownMembers J P₀ M e) (hw : w ∉ e)
    (hne : p ≠ w) (hP0 : P₀ p ≠ P₀ w) (hM : codeg J p w < M) :
    w ∉ envelope J P₀ M e := by
  intro hwU
  simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and] at hwU
  rcases Nat.eq_zero_or_pos (codeg J p w) with h0 | hpos
  · rcases hwU.1 p hp with h | h
    · exact hne h.symm
    · rcases h.2 with h' | h'
      · exact hP0 h'
      · omega
  · exact hwU.2 ⟨p, hp, ⟨hne, hP0, hpos, hM⟩, fun h => hw h.2⟩

/-- Case 2 counting: `numPoints ≥ 2 |e ∩ L|`. -/
theorem numPoints_ge {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e L : Finset (Fin n)} {v : Fin n} (hv : v ∈ e) (hvL : v ∉ L)
    (hav : ∀ c ∈ e, c ∈ L → avail J P₀ M v c) :
    2 * (e.filter (· ∈ L)).card ≤ numPoints J P₀ M e := by
  unfold numPoints
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun c => ({v, c} : Finset (Fin n)))
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
    have hcv : v ≠ c := fun h => hvL (h ▸ hc.2)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair hcv⟩, v, by simp, c, by simp, hav c hc.1 hc.2⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hv
    · exact hc.1
  · intro c hc c' hc' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc hc'
    have hcv : c ≠ v := fun h => hvL (h ▸ hc.2)
    have : c ∈ ({v, c'} : Finset (Fin n)) := by
      rw [← show ({v, c} : Finset (Fin n)) = {v, c'} from h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact absurd h1 hcv
    · exact h1

/-- Case 2 counting: `|U_e| - r < |e ∩ L|`. -/
theorem env_excess {e R L U : Finset (Fin n)} {r : ℕ} (her : e.card = r) (hRr : R.card < r)
    (_hLR : Disjoint L R) (heQ : ∀ z ∈ e, z ∈ L ∨ z ∈ R) (hU : U ⊆ e ∪ R) (hp : 0 < (e.filter (· ∈ L)).card) :
    U.card - r < (e.filter (· ∈ L)).card := by
  have h1 := Finset.card_le_card hU
  have h2 := Finset.card_union_add_card_inter e R
  have h3 := Finset.card_filter_add_card_filter_not (s := e) (fun z => z ∈ L)
  have h4 : e.filter (fun z => ¬ z ∈ L) ⊆ e ∩ R := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    exact Finset.mem_inter.mpr ⟨hz.1, (heQ z hz.1).resolve_left hz.2⟩
  have h5 := Finset.card_le_card h4
  omega

/-- The edge property of Lemma 6.1: at a completion-terminal state every genuine edge touching
`L` lies in one component of `A_Q`. Valid for every `M`. -/
theorem edge_reach {J : Finset (Finset (Fin n))} {r M : ℕ} {P₀ P : Fin n → Fin n}
    {R L : Finset (Fin n)} (hJ : ∀ e ∈ J, e.card = r) (hco : Coarsens P₀ P)
    (hterm : CompletionTerminal r J P₀ P M) (hRr : R.card < r)
    (hL : IsCompOf (blockGraph J P) R L) {e : Finset (Fin n)} (he : e ∈ J) {a₀ : Fin n}
    (ha₀ : a₀ ∈ e) (ha₀L : a₀ ∈ L) :
    ∀ x ∈ e, ∀ y ∈ e, (auxGraph J P M L (L ∪ R)).Reachable x y := by
  set A := auxGraph J P M L (L ∪ R) with hA
  have hQ : ∀ z ∈ e, z ∈ L ∪ R := fun z hz =>
    Finset.mem_union.mpr (mem_of_edge hL he ha₀ ha₀L hz)
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, y, hy, hxy⟩ := hcon
  by_cases hcase : ∃ b ∈ e, b ∈ L ∧ ¬ A.Reachable a₀ b
  · obtain ⟨b, hb, hbL, hab⟩ := hcase
    have hall : e ⊆ knownMembers J P₀ M e := by
      intro z hz
      by_cases hza : A.Reachable z a₀
      · have hzb : ¬ A.Reachable z b := fun h => hab (hza.symm.trans h)
        obtain ⟨h1, -, h3, h4⟩ := key_pair hco (hQ z hz) (hQ b hb) (Or.inr hbL) hzb
        exact mem_known hz hb ⟨h1, h3, codeg_pos he hz hb, h4⟩
      · obtain ⟨h1, -, h3, h4⟩ := key_pair hco (hQ z hz) (hQ a₀ ha₀) (Or.inr ha₀L) hza
        exact mem_known hz ha₀ ⟨h1, h3, codeg_pos he hz ha₀, h4⟩
    obtain ⟨h1, h2, h3, h4⟩ := key_pair hco (hQ a₀ ha₀) (hQ b hb) (Or.inl ha₀L) hab
    apply hterm e
    refine ⟨he, ⟨a₀, ha₀, b, hb, h1, h3, codeg_pos he ha₀ hb, h4⟩, ?_, ⟨a₀, ha₀, b, hb, h2⟩⟩
    have hcard : r ≤ (knownMembers J P₀ M e).card := by
      rw [← hJ e he]; exact Finset.card_le_card hall
    unfold CompletionTest
    have : r - (knownMembers J P₀ M e).card = 0 := by omega
    rw [this]; simp
  · push Not at hcase
    have hex : ∃ v ∈ e, ¬ A.Reachable v a₀ := by
      by_contra h
      push Not at h
      exact hxy ((h x hx).trans (h y hy).symm)
    obtain ⟨v, hv, hva⟩ := hex
    have hvL : v ∉ L := fun h => hva (hcase v hv h).symm
    have hvc : ∀ c ∈ e, c ∈ L → avail J P₀ M v c ∧ P v ≠ P c := by
      intro c hc hcL
      have : ¬ A.Reachable v c := fun h => hva (h.trans (hcase c hc hcL).symm)
      obtain ⟨h1, h2, h3, h4⟩ := key_pair hco (hQ v hv) (hQ c hc) (Or.inr hcL) this
      exact ⟨⟨h1, h3, codeg_pos he hv hc, h4⟩, h2⟩
    have hvK : v ∈ knownMembers J P₀ M e := mem_known hv ha₀ (hvc a₀ ha₀ ha₀L).1
    have haK : a₀ ∈ knownMembers J P₀ M e :=
      mem_known ha₀ hv (avail_symm (hvc a₀ ha₀ ha₀L).1)
    have henv : envelope J P₀ M e ⊆ e ∪ R := by
      intro w hw
      have hw' := hw
      simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      have hwQ : w ∈ L ∨ w ∈ R := by
        rcases hw'.1 a₀ haK with h | h
        · exact Or.inl (h ▸ ha₀L)
        · exact hL.2.2 a₀ ha₀L w (blockGraph_mono hco h)
      rcases hwQ with hwL | hwR
      · by_contra hwe
        have hwe' : w ∉ e := fun h => hwe (Finset.mem_union_left _ h)
        by_cases hra : A.Reachable a₀ w
        · have hn : ¬ A.Reachable v w := fun h => hva (h.trans hra.symm)
          obtain ⟨h1, -, h3, h4⟩ :=
            key_pair hco (hQ v hv) (Finset.mem_union_left _ hwL) (Or.inr hwL) hn
          exact not_mem_envelope hvK hwe' h1 h3 h4 hw
        · obtain ⟨h1, -, h3, h4⟩ :=
            key_pair hco (hQ a₀ ha₀) (Finset.mem_union_left _ hwL) (Or.inr hwL) hra
          exact not_mem_envelope haK hwe' h1 h3 h4 hw
      · exact Finset.mem_union_right _ hwR
    have hex' := env_excess (hJ e he) hRr hL.1 (fun z hz => Finset.mem_union.mp (hQ z hz)) henv
      (Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀L⟩⟩)
    have hnp := numPoints_ge (J := J) (P₀ := P₀) (M := M) hv hvL (fun c hc hcL => (hvc c hc hcL).1)
    apply hterm e
    refine ⟨he, ⟨v, hv, a₀, ha₀, (hvc a₀ ha₀ ha₀L).1⟩, ?_, ⟨v, hv, a₀, ha₀, (hvc a₀ ha₀ ha₀L).2⟩⟩
    unfold CompletionTest
    have := min_le_right (r - (knownMembers J P₀ M e).card) ((envelope J P₀ M e).card - r)
    omega

/-- **Lemma 6.1, general form** (any `M`, any residual `J` all of whose edges have size `r`). -/
theorem lemma_6_1_gen {J : Finset (Finset (Fin n))} {r M : ℕ} {P₀ P : Fin n → Fin n}
    {R L : Finset (Fin n)} (hJ : ∀ e ∈ J, e.card = r) (hco : Coarsens P₀ P)
    (hterm : CompletionTerminal r J P₀ P M) (hRr : R.card < r)
    (hL : IsCompOf (blockGraph J P) R L) (hN : nbhd (blockGraph J P) L = R) :
    ((auxGraph J P M L (L ∪ R)).induce ((L ∪ R : Finset (Fin n)) : Set (Fin n))).Connected := by
  set A := auxGraph J P M L (L ∪ R) with hA
  have hedge : ∀ u w, (blockGraph J P).Adj u w → u ∈ L → w ∈ L ∪ R → A.Reachable u w := by
    intro u w h hu hw
    rcases h.2 with h' | h'
    · exact SimpleGraph.Adj.reachable ⟨h.1, Finset.mem_union_left _ hu, hw, Or.inl h'⟩
    · obtain ⟨e, he⟩ := Finset.card_pos.mp h'
      simp only [Finset.mem_filter] at he
      exact edge_reach hJ hco hterm hRr hL he.1 he.2.1 hu u he.2.1 w he.2.2
  obtain ⟨⟨a, haL⟩⟩ := hL.2.1.nonempty
  have haL' : a ∈ L := haL
  have hLreach : ∀ u ∈ L, A.Reachable a u := by
    intro u hu
    obtain ⟨p⟩ := hL.2.1.preconnected ⟨a, haL⟩ ⟨u, hu⟩
    suffices H : ∀ (x y : ((L : Finset (Fin n)) : Set (Fin n)))
        (_ : ((blockGraph J P).induce ((L : Finset (Fin n)) : Set (Fin n))).Walk x y),
        A.Reachable x.1 y.1 from H _ _ p
    intro x y q
    induction q with
    | nil => rfl
    | cons h q ih =>
      rename_i b c d
      have hc : (c : Fin n) ∈ L := c.2
      have hb : (b : Fin n) ∈ L := b.2
      exact (hedge b c h hb (Finset.mem_union_left _ hc)).trans ih
  have hall : ∀ u ∈ L ∪ R, A.Reachable a u := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact hLreach u h
    · rw [← hN] at h
      simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨-, w, hw, hadj⟩ := h
      exact (hLreach w hw).trans (hedge w u hadj hw hu)
  have hs : ∀ u v, A.Adj u v → u ∈ ((L ∪ R : Finset (Fin n)) : Set (Fin n)) →
      v ∈ ((L ∪ R : Finset (Fin n)) : Set (Fin n)) := fun u v h _ => h.2.2.1
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have haQ : a ∈ ((L ∪ R : Finset (Fin n)) : Set (Fin n)) := by simp [haL']
  refine ⟨⟨a, haQ⟩, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨p⟩ := hall u (by simpa using hu)
  exact reach_induce_of_walk A _ hs p haQ hu

/-- Two distinct components of `G − R` are disjoint. -/
theorem comp_sub {G : SimpleGraph (Fin n)} {R L₁ L₂ : Finset (Fin n)} (h1 : IsCompOf G R L₁)
    (h2 : IsCompOf G R L₂) {z : Fin n} (hz1 : z ∈ L₁) (hz2 : z ∈ L₂) : L₁ ⊆ L₂ := by
  intro w hw
  obtain ⟨p⟩ := h1.2.1.preconnected ⟨z, hz1⟩ ⟨w, hw⟩
  suffices H : ∀ (x y : ((L₁ : Finset (Fin n)) : Set (Fin n)))
      (_ : (G.induce ((L₁ : Finset (Fin n)) : Set (Fin n))).Walk x y),
      (x : Fin n) ∈ L₂ → (y : Fin n) ∈ L₂ from H _ _ p hz2
  intro x y q
  induction q with
  | nil => exact id
  | cons h q ih =>
    rename_i b c d
    intro hb
    apply ih
    have hc : (c : Fin n) ∈ L₁ := c.2
    rcases h2.2.2 _ hb _ h with h' | h'
    · exact h'
    · exact absurd h' (Finset.disjoint_left.mp h1.1 hc)

theorem comp_disjoint {G : SimpleGraph (Fin n)} {R L₁ L₂ : Finset (Fin n)}
    (h1 : IsCompOf G R L₁) (h2 : IsCompOf G R L₂) (hne : L₁ ≠ L₂) : Disjoint L₁ L₂ := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  exact hne (Finset.Subset.antisymm (comp_sub h1 h2 hz1 hz2) (comp_sub h2 h1 hz2 hz1))

theorem two_Mpow_ge {k : ℕ} (hk : 2 ≤ k) : k ≤ 2 * Mpow k := by
  unfold Mpow
  have hc : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
  calc k ≤ 2 ^ Nat.clog 2 k := h
    _ = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ']; congr 1; omega

/-- **Theorem 6.2 (a), general form** (`2 ≤ k`). -/
theorem thm_6_2_a {E D : Finset (Finset (Fin n))} {r k : ℕ} (hk : 2 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) {P₀ P : Fin n → Fin n} (hco : Coarsens P₀ P)
    (hP : Safe E k P) (hterm : CompletionTerminal r (E \ D) P₀ P (Mpow k))
    {R : Finset (Fin n)} (hRr : R.card < r) (hR : IsMinCliqueSep (blockGraph (E \ D) P) R) :
    ∀ S : Finset (Fin n), (∃ u ∈ R, ∃ v ∈ R, u ∈ S ∧ v ∉ S) → k ≤ cut E S := by
  rintro S ⟨u, hu, v, hv, huS, hvS⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨-, L₁, L₂, hne, hL1, hL2, hN1, hN2⟩ := hR
  have hJ : ∀ e ∈ E \ D, e.card = r := fun e he => hE e (Finset.mem_sdiff.mp he).1
  have fam : ∀ L : Finset (Fin n), IsCompOf (blockGraph (E \ D) P) R L →
      nbhd (blockGraph (E \ D) P) L = R →
      ∃ F ⊆ bdry E S, Mpow k ≤ F.card ∧ ∀ e ∈ F, e ⊆ L ∪ R := by
    intro L hL hN
    have hconn := lemma_6_1_gen hJ hco hterm hRr hL hN
    have hreach : (auxGraph (E \ D) P (Mpow k) L (L ∪ R)).Reachable u v := by
      obtain ⟨p⟩ := hconn.preconnected ⟨u, by simp [hu]⟩ ⟨v, by simp [hv]⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    obtain ⟨x, y, hxy, hxS, hyS⟩ := exists_cross _ (· ∈ S) hreach huS hvS
    rcases hxy.2.2.2 with h | ⟨hxyL, hM⟩
    · exact absurd ((hP S hlt x y h).mp hxS) hyS
    · refine ⟨(E \ D).filter (fun e => x ∈ e ∧ y ∈ e), ?_, hM, ?_⟩
      · intro e he
        simp only [Finset.mem_filter] at he
        simp only [bdry, Finset.mem_filter]
        exact ⟨(Finset.mem_sdiff.mp he.1).1, ⟨x, Finset.mem_inter.mpr ⟨he.2.1, hxS⟩⟩,
          ⟨y, Finset.mem_sdiff.mpr ⟨he.2.2, hyS⟩⟩⟩
      · intro e he z hz
        simp only [Finset.mem_filter] at he
        rcases hxyL with hxL | hyL
        · exact Finset.mem_union.mpr (mem_of_edge hL he.1 he.2.1 hxL hz)
        · exact Finset.mem_union.mpr (mem_of_edge hL he.1 he.2.2 hyL hz)
  obtain ⟨F₁, hF1, hc1, hs1⟩ := fam L₁ hL1 hN1
  obtain ⟨F₂, hF2, hc2, hs2⟩ := fam L₂ hL2 hN2
  have hdL := comp_disjoint hL1 hL2 hne
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : e ⊆ R := by
      intro z hz
      rcases Finset.mem_union.mp (hs1 e he1 hz) with h | h
      · rcases Finset.mem_union.mp (hs2 e he2 hz) with h' | h'
        · exact absurd h' (Finset.disjoint_left.mp hdL h)
        · exact h'
      · exact h
    have h1 := Finset.card_le_card hsub
    have hmem : e ∈ E := (Finset.mem_filter.mp (hF1 he1)).1
    have h2 := hE e hmem
    omega
  have hcut : F₁.card + F₂.card ≤ cut E S := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hF1 hF2)
  have h2M := two_Mpow_ge hk
  omega

/-- **Theorem 6.2 (b), general form**: merging is safe given (a). -/
theorem merge_safe {E : Finset (Finset (Fin n))} {k : ℕ} {P : Fin n → Fin n}
    (hP : Safe E k P) {R : Finset (Fin n)}
    (ha : ∀ S : Finset (Fin n), (∃ u ∈ R, ∃ v ∈ R, u ∈ S ∧ v ∉ S) → k ≤ cut E S)
    (P' : Fin n → Fin n) (hm : IsMergeOf P R P') : Safe E k P' := by
  intro S hS u v huv
  rcases (hm u v).mp huv with h | ⟨⟨a, haR, hau⟩, ⟨b, hbR, hbv⟩⟩
  · exact hP S hS u v h
  · have h1 := hP S hS a u hau
    have h2 := hP S hS b v hbv
    have h3 : a ∈ S ↔ b ∈ S := by
      constructor
      · intro haS; by_contra hbS; exact absurd (ha S ⟨a, haR, b, hbR, haS, hbS⟩) (by omega)
      · intro hbS; by_contra haS; exact absurd (ha S ⟨b, hbR, a, haR, hbS, haS⟩) (by omega)
    rw [← h1, ← h2]; exact h3

end HypRecov.FG

theorem solution {n : ℕ} (E D : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (hD : D ⊆ E) (P₀ P : Fin n → Fin n) (hco : Coarsens P₀ P)
    (hP : Safe E k P) (hterm : CompletionTerminal r (E \ D) P₀ P (Mpow k))
    (R L : Finset (Fin n)) (hR : (blockGraph (E \ D) P).IsClique (R : Set (Fin n)))
    (hRr : R.card < r) (hL : IsCompOf (blockGraph (E \ D) P) R L)
    (hN : nbhd (blockGraph (E \ D) P) L = R) :
    ((auxGraph (E \ D) P (Mpow k) L (L ∪ R)).induce ((L ∪ R : Finset (Fin n)) : Set (Fin n))).Connected :=
  HypRecov.FG.lemma_6_1_gen (fun e he => hE e (Finset.mem_sdiff.mp he).1) hco hterm hRr hL hN
