-- Prove2me | solution 1 for NetBilinear.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:15:24.167947+00:00
-- url     : https://prove2.me/submissions/8fde77f6-0006-4e8c-bbec-32b64a707c57

import Mathlib
import Definitions.hex_ea.hex_95.Def_NetBilinear_Network
import Definitions.hex_39.hex_52.Def_NetBilinear_Supplement_IsECRAssignment
import Definitions.hex_9a.hex_c6.Def_NetBilinear_Supplement_VerticallyConnected
import Definitions.hex_40.hex_bd.Def_NetBilinear_Supplement_ForestConditions
import Definitions.hex_b5.hex_9e.Def_NetBilinear_Supplement_Algorithm1

open NetBilinear
open NetBilinear.Supplement

/-- **Theorem 3: the assignment produced by Algorithm 1 from a forest structure satisfying the
conditions of Propositions 4 and 6 is an EC&R assignment of class `l±`.**
Khademnia & Davarnia, *Convexification of Bilinear Terms over Network Polytopes*,
arXiv:2302.14151v2, Theorem 3, p.18: "Consider set S with Ξ that represents the network polytope
corresponding to the network G = (V,A). Let F̄j, for each j ∈ M, be a forest in the parallel
network Gj, composed of trees T̄jk for k ∈ Γj, where Γj is an index set, that satisfies the
conditions (i)–(iii) of Propositions 4 and 6 with the corresponding node sets Ĩj, the connection
node set Ĩ, the connection arc set J̃, and the class l. Then, the assignment
[I1,...,Im, Ī | J, J̄] obtained from Algorithm 1 is an EC&R assignment for class-l±."

Hypotheses: `G` is a finite network without self-loops (parallel arcs allowed), `m = |M| > 1`
(§3.2, p.10), the class `l` has its unique entry `A^l_{j'i'} = 1` (base term `y_{j'} x_{i'}`),
and the trees `T j k` (`k ∈ Γ j`) of the forests `F̄^j`, with node sets `Ĩ_j = It j`,
connection nodes `Ĩ = Ic` and connection arcs `J̃ = Jc`, satisfy conditions (i)–(iii) of
Propositions 4 and 6 (`ForestConditions`). For both class signs `σ` ("class-l±") and every
final state `st` of every terminating run of Algorithm 1:
1. every member of `Ĩ_j` (each `j`), `Ĩ` and `J̃` has received a label, and
2. the output `[I_1, …, I_m, Ī | J, J̄]` of lines 47–59 is an EC&R assignment of class `l^σ`
   for the network rows `E = G.incRow` (bilinear terms `y_j x_k`, `j ∈ M`, `k ∈ A`).

**Formalization Note.** (Correction.) `ForestConditions` states Proposition 6 (iii) with
"adjacent to no other node of `Ĩ ∪ Ĩ_j`" in place of the printed "adjacent to no other nodes
in that set" (`Ĩ ∩ Ĩ_j`), under which the theorem is false: for `m = 2`, `V = {p, u, w}`, arcs
`i' = (p, w)`, `a = (u, w)`, `j' = 1`, `Ĩ_1 = {u, w}`, `Ĩ_2 = ∅`, `Ĩ = {u}`, `J̃ = ∅`, every
printed condition holds, Algorithm 1 outputs `I_1 = {w⁺, u⁺}`, `Ī = {u⁻}` (class `l⁺`), which
needs 3 canceled terms while only `y_1x_{i'}` and `y_1x_a` can cancel. Conclusion 1 is step (I)
of the proof (p.18–19); it makes the output of lines 47–59 well defined. -/
theorem solution {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] (hm : 1 < Fintype.card M)
    (G : Network V A) (i' : A) (j' : M) (It : M → Finset V) (Ic : Finset V) (Jc : Finset A)
    (Γ : M → Type*) [∀ j, Fintype (Γ j)] (T : (j : M) → Γ j → G.underlying.Subgraph)
    (hF : ForestConditions G It Ic Jc i' j' Γ T)
    (σ : Sign) (st : State V A M) (hrun : Algorithm1 G It Ic Jc i' j' σ st) :
    (∀ k, IsMember It Ic Jc k → st.lab k ≠ none) ∧
    IsECRAssignment G.incRow i' j' σ (alg1I It st) (alg1Ibar Ic st) (alg1J Jc st)
      (alg1Jbar Jc st) := by
        classical
        have hamem : ∀ (i : Member V A M) s k, assign G It Ic Jc i s k ≠ none → IsMember It Ic Jc k := by
          intro i s k h
          cases i <;> cases k <;> simp only [assign, IsMember] at h ⊢ <;> (try split_ifs at h with h1 h2) <;>
            first | exact absurd rfl h | exact h1.1 | exact h2.1 | (obtain ⟨rfl, x, _⟩ := h1; exact x) | (obtain ⟨x, y⟩ := h1; subst y; exact x) | (obtain ⟨x, y⟩ := h2; subst y; exact x)
        have hA1 : ∀ v w j s, w ∈ It j → G.underlying.Adj v w →
            assign G It Ic Jc (.node v j) s (.node w j) ≠ none := by
          intro v w j s h1 h2; simp [assign, h1, h2]
        have hA2 : ∀ v w j s, w ∈ Ic → G.underlying.Adj v w →
            assign G It Ic Jc (.node v j) s (.conn w) ≠ none := by
          intro v w j s h1 h2; simp [assign, h1, h2]
        have hA3 : ∀ v a j s, a ∈ Jc → (G.tail a = v ∨ G.head a = v) →
            assign G It Ic Jc (.node v j) s (.arc a) ≠ none := by
          intro v a j s h1 h2; simp only [assign]; split_ifs with h3 h4 <;> simp_all
        have hA4 : ∀ v w j s, w ∈ It j → (w = v ∨ G.underlying.Adj v w) →
            assign G It Ic Jc (.conn v) s (.node w j) ≠ none := by
          intro v w j s h1 h2; simp only [assign]; split_ifs with h3 h4 <;> simp_all
        have hA5 : ∀ v w s, w ∈ Ic → G.underlying.Adj v w →
            assign G It Ic Jc (.conn v) s (.conn w) ≠ none := by
          intro v w s h1 h2; simp [assign, h1, h2]
        have hA6 : ∀ v a s, a ∈ Jc → (G.tail a = v ∨ G.head a = v) →
            assign G It Ic Jc (.conn v) s (.arc a) ≠ none := by
          intro v a s h1 h2; simp only [assign]; split_ifs with h3 h4 <;> simp_all
        have hA7 : ∀ a w j s, w ∈ It j → (w = G.tail a ∨ w = G.head a) →
            assign G It Ic Jc (.arc a) s (.node w j) ≠ none := by
          intro a w j s h1 h2; simp only [assign]; split_ifs with h3 h4 <;> simp_all
        have hA8 : ∀ a w s, w ∈ Ic → (w = G.tail a ∨ w = G.head a) →
            assign G It Ic Jc (.arc a) s (.conn w) ≠ none := by
          intro a w s h1 h2; simp only [assign]; split_ifs with h3 h4 <;> simp_all
        obtain ⟨hTree, hDisj, hCover, hVconn, hUT, hArcU, hBase, hConnArc, hDouble⟩ := hF
        have hadj : ∀ v w, G.underlying.Adj v w ↔ v ≠ w ∧
            ((∃ k, G.tail k = v ∧ G.head k = w) ∨ (∃ k, G.tail k = w ∧ G.head k = v)) := by
          intro v w; simp [Network.underlying, SimpleGraph.fromRel_adj]
        have hadjk : ∀ k, G.underlying.Adj (G.tail k) (G.head k) := fun k =>
          (hadj _ _).2 ⟨G.loopless k, Or.inl ⟨k, rfl, rfl⟩⟩
        have hdn1 : ∀ j v, v ∈ Ic → v ∈ It j → ∀ w, (w ∈ Ic ∨ w ∈ It j) → ¬ G.underlying.Adj v w :=
          fun j v h1 h2 w hw => (hDouble j v (Finset.mem_inter.2 ⟨h1, h2⟩)).1 w (by
            rcases hw with hw | hw <;> simp [hw])
        have hdn2 : ∀ j v, v ∈ Ic → v ∈ It j → ∀ a ∈ Jc, G.tail a ≠ v ∧ G.head a ≠ v :=
          fun j v h1 h2 => (hDouble j v (Finset.mem_inter.2 ⟨h1, h2⟩)).2.1
        have hdn3 : ∀ v, v ∈ Ic → v ∈ It j' → G.tail i' ≠ v ∧ G.head i' ≠ v :=
          fun v h1 h2 => (hDouble j' v (Finset.mem_inter.2 ⟨h1, h2⟩)).2.2 rfl
        have hca : ∀ a ∈ Jc, ∀ j, ¬ ((G.tail a ∈ Ic ∨ G.tail a ∈ It j) ∧ (G.head a ∈ Ic ∨ G.head a ∈ It j)) := by
          intro a ha j h; exact hConnArc a ha j (by simpa [Finset.mem_union] using h)
        have hbase' : (i' ∈ Jc ∧ ¬ (G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') ∧ ¬ (G.head i' ∈ Ic ∨ G.head i' ∈ It j')) ∨
            (i' ∉ Jc ∧ (((G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') ∧ ¬ (G.head i' ∈ Ic ∨ G.head i' ∈ It j')) ∨
              (¬ (G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') ∧ (G.head i' ∈ Ic ∨ G.head i' ∈ It j')))) := by
          have h3 : i' ∈ Jc → ¬ ((G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') ∧ (G.head i' ∈ Ic ∨ G.head i' ∈ It j')) :=
            fun h => hca i' h j'
          simp only [Finset.mem_union] at hBase
          unfold Xor at hBase
          rcases hBase with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · left
            refine ⟨h1, fun hc => ?_, fun hc => ?_⟩
            · exact h2 (Or.inl ⟨hc, fun hd => h3 h1 ⟨hc, hd⟩⟩)
            · exact h2 (Or.inr ⟨hc, fun hd => h3 h1 ⟨hd, hc⟩⟩)
          · right
            refine ⟨h1, ?_⟩
            rcases h2 with h2 | h2
            · exact Or.inl h2
            · exact Or.inr ⟨h2.2, h2.1⟩
        let val : Option Sign → ℝ := fun o => match o with | none => 0 | some s => s.toReal
        let F : (Member V A M → Option Sign) → M → A → ℝ := fun lab j k =>
          (if k = i' ∧ j = j' then σ.toReal else 0)
          + (if G.tail k ∈ It j then val (lab (.node (G.tail k) j)) else 0)
          - (if G.head k ∈ It j then val (lab (.node (G.head k) j)) else 0)
          - (if G.tail k ∈ Ic then val (lab (.conn (G.tail k))) else 0)
          + (if G.head k ∈ Ic then val (lab (.conn (G.head k))) else 0)
          - (if k ∈ Jc then val (lab (.arc k)) else 0)
        let touch : M → A → Member V A M → Prop := fun j k m =>
          m = .node (G.tail k) j ∨ m = .node (G.head k) j ∨ m = .conn (G.tail k) ∨
            m = .conn (G.head k) ∨ m = .arc k
        let Good : (Member V A M → Option Sign) → M × A → Prop := fun lab p =>
          (∀ m, touch p.1 p.2 m → IsMember It Ic Jc m → lab m ≠ none) ∧ F lab p.1 p.2 = 0 ∧
          ((p.2 = i' ∧ p.1 = j') ∨ ∃ m, touch p.1 p.2 m ∧ IsMember It Ic Jc m ∧ lab m ≠ none)
        obtain ⟨T₀, hT0v, hT0t⟩ := hUT
        have hU : ∀ v, v ∈ T₀.verts ↔ v ∈ Ic ∨ ∃ j, v ∈ It j := by
          intro v; rw [hT0v]; simp
        have hind : ∀ (H : G.underlying.Subgraph), H.coe.Connected → ∀ P : V → Prop,
            (∀ x y, H.Adj x y → P x → P y) → ∀ x ∈ H.verts, ∀ y ∈ H.verts, P x → P y := by
          intro H hH P hP x hx y hy hPx
          obtain ⟨w⟩ := hH.preconnected ⟨x, hx⟩ ⟨y, hy⟩
          suffices ∀ (a b : H.verts) (w : H.coe.Walk a b), P a.1 → P b.1 from this _ _ w hPx
          intro a b w
          induction w with
          | nil => exact id
          | cons h _ ih => exact fun ha => ih (hP _ _ h ha)
        have hnbr : ∀ v ∈ T₀.verts, ∀ x ∈ T₀.verts, x ≠ v → ∃ y ∈ T₀.verts, G.underlying.Adj v y := by
          intro v hv x hx hne
          obtain ⟨w⟩ := hT0t.isConnected.preconnected ⟨v, hv⟩ ⟨x, hx⟩
          cases w with
          | nil => exact absurd rfl hne
          | cons h _ => exact ⟨_, Subtype.property _, T₀.adj_sub h⟩
        have hinc : ∀ v j, v ∈ Ic → v ∈ It j → ∃ k0, G.tail k0 = v ∨ G.head k0 = v := by
          intro v j hv1 hv2
          by_cases hi : G.tail i' = v ∨ G.head i' = v
          · exact ⟨i', hi⟩
          push_neg at hi
          have hvU : v ∈ T₀.verts := (hU v).2 (Or.inl hv1)
          have : ∃ x ∈ T₀.verts, x ≠ v := by
            rcases hbase' with ⟨h1, _, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h2⟩⟩
            · rcases hArcU i' h1 with h | h
              · exact ⟨_, by rw [hT0v]; exact h, hi.1⟩
              · exact ⟨_, by rw [hT0v]; exact h, hi.2⟩
            · exact ⟨_, (hU _).2 (h2.elim Or.inl (fun h => Or.inr ⟨j', h⟩)), hi.1⟩
            · exact ⟨_, (hU _).2 (h2.elim Or.inl (fun h => Or.inr ⟨j', h⟩)), hi.2⟩
          obtain ⟨x, hx, hne⟩ := this
          obtain ⟨y, _, hy⟩ := hnbr v hvU x hx hne
          obtain ⟨_, ⟨k0, h1, _⟩ | ⟨k0, _, h1⟩⟩ := (hadj v y).1 hy
          · exact ⟨k0, Or.inl h1⟩
          · exact ⟨k0, Or.inr h1⟩
        have hnb : ∀ j k0, (G.tail k0 ∈ Ic ∨ G.tail k0 ∈ It j) → (G.head k0 ∈ Ic ∨ G.head k0 ∈ It j) →
            ¬ (k0 = i' ∧ j = j') := by
          rintro j k0 h1 h2 ⟨rfl, rfl⟩
          rcases hbase' with ⟨h3, _⟩ | ⟨_, ⟨_, h4⟩ | ⟨h4, _⟩⟩
          · exact hca _ h3 _ ⟨h1, h2⟩
          · exact h4 h2
          · exact h4 h1
        have hnb2 : ∀ j k0, k0 ∈ Jc → ((G.tail k0 ∈ Ic ∨ G.tail k0 ∈ It j) ∨ (G.head k0 ∈ Ic ∨ G.head k0 ∈ It j)) →
            ¬ (k0 = i' ∧ j = j') := by
          rintro j k0 h0 h1 ⟨rfl, rfl⟩
          rcases hbase' with ⟨_, h3, h4⟩ | ⟨h3, _⟩
          · exact h1.elim h3 h4
          · exact h3 h0
        have hflip : ∀ s : Sign, val (some s.flip) = - val (some s) := by
          intro s; cases s <;> simp [val, Sign.flip, Sign.toReal]
        have hkey : ∀ (i : Member V A M) s k s', IsMember It Ic Jc i →
            assign G It Ic Jc i s k = some s' → ∃ p : M × A, touch p.1 p.2 k ∧
            (∀ m, touch p.1 p.2 m → IsMember It Ic Jc m → m = i ∨ m = k) ∧
            (∀ lab' : Member V A M → Option Sign, lab' i = some s → lab' k = some s' → F lab' p.1 p.2 = 0) := by
          intro i s k s' hi hk
          cases i with
          | node v j =>
            have hv : v ∈ It j := hi
            cases k with
            | node w j2 =>
              simp only [assign] at hk
              split_ifs at hk with hc
              obtain ⟨hj, hw, hvw⟩ := hc
              subst j2
              cases hk
              have hvC : v ∉ Ic := fun h => hdn1 j _ h hv _ (Or.inr hw) hvw
              have hwC : w ∉ Ic := fun h => hdn1 j _ h hw _ (Or.inr hv) hvw.symm
              obtain ⟨_, ⟨k0, ht, hh⟩ | ⟨k0, ht, hh⟩⟩ := (hadj v w).1 hvw <;> subst ht hh
              all_goals
                have hJ : k0 ∉ Jc := fun h => hca k0 h j ⟨Or.inr (by assumption), Or.inr (by assumption)⟩
                have hb := hnb j k0 (Or.inr (by assumption)) (Or.inr (by assumption))
                refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hw, hvC, hwC, hJ, h1, h2, if_true, if_false]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | conn w =>
              simp only [assign] at hk
              split_ifs at hk with hc
              obtain ⟨hw, hvw⟩ := hc
              cases hk
              have hvC : v ∉ Ic := fun h => hdn1 j _ h hv _ (Or.inl hw) hvw
              have hwI : w ∉ It j := fun h => hdn1 j _ hw h _ (Or.inr hv) hvw.symm
              obtain ⟨_, ⟨k0, ht, hh⟩ | ⟨k0, ht, hh⟩⟩ := (hadj v w).1 hvw <;> subst ht hh
              · have hJ : k0 ∉ Jc := fun h => hca k0 h j ⟨Or.inr hv, Or.inl hw⟩
                have hb := hnb j k0 (Or.inr hv) (Or.inl hw)
                refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hw, hvC, hwI, hJ, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · have hJ : k0 ∉ Jc := fun h => hca k0 h j ⟨Or.inl hw, Or.inr hv⟩
                have hb := hnb j k0 (Or.inl hw) (Or.inr hv)
                refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hw, hvC, hwI, hJ, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | arc a =>
              simp only [assign] at hk
              split_ifs at hk with hc hc2
              · obtain ⟨ha, rfl⟩ := hc
                cases hk
                have hvC : G.tail a ∉ Ic := fun h => (hdn2 j _ h hv a ha).1 rfl
                have hh1 : G.head a ∉ Ic := fun h => hca a ha j ⟨Or.inr hv, Or.inl h⟩
                have hh2 : G.head a ∉ It j := fun h => hca a ha j ⟨Or.inr hv, Or.inr h⟩
                have hb := hnb2 j a ha (Or.inl (Or.inr hv))
                refine ⟨(j, a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hvC, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · obtain ⟨ha, rfl⟩ := hc2
                cases hk
                have hvC : G.head a ∉ Ic := fun h => (hdn2 j _ h hv a ha).2 rfl
                have hh1 : G.tail a ∉ Ic := fun h => hca a ha j ⟨Or.inl h, Or.inr hv⟩
                have hh2 : G.tail a ∉ It j := fun h => hca a ha j ⟨Or.inr h, Or.inr hv⟩
                have hb := hnb2 j a ha (Or.inr (Or.inr hv))
                refine ⟨(j, a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hvC, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
          | conn v =>
            have hv : v ∈ Ic := hi
            cases k with
            | node w j =>
              simp only [assign] at hk
              split_ifs at hk with hc hc2
              · obtain ⟨hw, hwv⟩ := hc
                subst w
                cases hk
                obtain ⟨k0, hk0⟩ := hinc v j hv hw
                rcases hk0 with ht | ht <;> subst ht
                · have hoC : G.head k0 ∉ Ic := fun h => hdn1 j _ hv hw _ (Or.inl h) (hadjk k0)
                  have hoI : G.head k0 ∉ It j := fun h => hdn1 j _ hv hw _ (Or.inr h) (hadjk k0)
                  have hJ : k0 ∉ Jc := fun h => (hdn2 j _ hv hw k0 h).1 rfl
                  have hb : ¬ (k0 = i' ∧ j = j') := by
                    rintro ⟨rfl, rfl⟩; exact (hdn3 _ hv hw).1 rfl
                  refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                  · intro m hm hmem
                    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                  · intro lab' h1 h2
                    simp only [F, hb, hv, hw, hoC, hoI, hJ, h1, h2, if_true, if_false, hflip]
                    simp
                    try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
                · have hoC : G.tail k0 ∉ Ic := fun h => hdn1 j _ hv hw _ (Or.inl h) (hadjk k0).symm
                  have hoI : G.tail k0 ∉ It j := fun h => hdn1 j _ hv hw _ (Or.inr h) (hadjk k0).symm
                  have hJ : k0 ∉ Jc := fun h => (hdn2 j _ hv hw k0 h).2 rfl
                  have hb : ¬ (k0 = i' ∧ j = j') := by
                    rintro ⟨rfl, rfl⟩; exact (hdn3 _ hv hw).2 rfl
                  refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                  · intro m hm hmem
                    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                  · intro lab' h1 h2
                    simp only [F, hb, hv, hw, hoC, hoI, hJ, h1, h2, if_true, if_false, hflip]
                    simp
                    try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · obtain ⟨hw, hvw⟩ := hc2
                cases hk
                have hvI : v ∉ It j := fun h => hdn1 j v hv h w (Or.inr hw) hvw
                have hwC : w ∉ Ic := fun h => hdn1 j w h hw v (Or.inl hv) hvw.symm
                obtain ⟨_, ⟨k0, ht, hh⟩ | ⟨k0, ht, hh⟩⟩ := (hadj v w).1 hvw <;> subst ht hh
                · have hJ : k0 ∉ Jc := fun h => hca k0 h j ⟨Or.inl hv, Or.inr hw⟩
                  have hb := hnb j k0 (Or.inl hv) (Or.inr hw)
                  refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                  · intro m hm hmem
                    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                  · intro lab' h1 h2
                    simp only [F, hb, hv, hw, hvI, hwC, hJ, h1, h2, if_true, if_false, hflip]
                    simp
                    try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
                · have hJ : k0 ∉ Jc := fun h => hca k0 h j ⟨Or.inr hw, Or.inl hv⟩
                  have hb := hnb j k0 (Or.inr hw) (Or.inl hv)
                  refine ⟨(j, k0), by simp [touch], ?_, ?_⟩
                  · intro m hm hmem
                    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                  · intro lab' h1 h2
                    simp only [F, hb, hv, hw, hvI, hwC, hJ, h1, h2, if_true, if_false, hflip]
                    simp
                    try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | conn w =>
              simp only [assign] at hk
              split_ifs at hk with hc
              obtain ⟨hw, hvw⟩ := hc
              cases hk
              have hvI : v ∉ It j' := fun h => hdn1 j' v hv h w (Or.inl hw) hvw
              have hwI : w ∉ It j' := fun h => hdn1 j' w hw h v (Or.inl hv) hvw.symm
              obtain ⟨_, ⟨k0, ht, hh⟩ | ⟨k0, ht, hh⟩⟩ := (hadj v w).1 hvw <;> subst ht hh
              all_goals
                have hJ : k0 ∉ Jc := fun h => hca k0 h j' ⟨Or.inl (by assumption), Or.inl (by assumption)⟩
                have hb := hnb j' k0 (Or.inl (by assumption)) (Or.inl (by assumption))
                refine ⟨(j', k0), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hw, hvI, hwI, hJ, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | arc a =>
              simp only [assign] at hk
              split_ifs at hk with hc hc2
              · obtain ⟨ha, hav⟩ := hc
                subst v
                cases hk
                have hvI : G.tail a ∉ It j' := fun h => (hdn2 j' _ hv h a ha).1 rfl
                have hh1 : G.head a ∉ Ic := fun h => hca a ha j' ⟨Or.inl hv, Or.inl h⟩
                have hh2 : G.head a ∉ It j' := fun h => hca a ha j' ⟨Or.inl hv, Or.inr h⟩
                have hb := hnb2 j' a ha (Or.inl (Or.inl hv))
                refine ⟨(j', a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hvI, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · obtain ⟨ha, hav⟩ := hc2
                subst v
                cases hk
                have hvI : G.head a ∉ It j' := fun h => (hdn2 j' _ hv h a ha).2 rfl
                have hh1 : G.tail a ∉ Ic := fun h => hca a ha j' ⟨Or.inl h, Or.inl hv⟩
                have hh2 : G.tail a ∉ It j' := fun h => hca a ha j' ⟨Or.inr h, Or.inl hv⟩
                have hb := hnb2 j' a ha (Or.inr (Or.inl hv))
                refine ⟨(j', a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hv, hvI, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
          | arc a =>
            have ha : a ∈ Jc := hi
            cases k with
            | node w j =>
              simp only [assign] at hk
              split_ifs at hk with hc hc2
              · obtain ⟨hw, hwa⟩ := hc
                subst w
                cases hk
                have htC : G.tail a ∉ Ic := fun h => (hdn2 j _ h hw a ha).1 rfl
                have hh1 : G.head a ∉ Ic := fun h => hca a ha j ⟨Or.inr hw, Or.inl h⟩
                have hh2 : G.head a ∉ It j := fun h => hca a ha j ⟨Or.inr hw, Or.inr h⟩
                have hb := hnb2 j a ha (Or.inl (Or.inr hw))
                refine ⟨(j, a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hw, htC, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · obtain ⟨hw, hwa⟩ := hc2
                subst w
                cases hk
                have htC : G.head a ∉ Ic := fun h => (hdn2 j _ h hw a ha).2 rfl
                have hh1 : G.tail a ∉ Ic := fun h => hca a ha j ⟨Or.inl h, Or.inr hw⟩
                have hh2 : G.tail a ∉ It j := fun h => hca a ha j ⟨Or.inr h, Or.inr hw⟩
                have hb := hnb2 j a ha (Or.inr (Or.inr hw))
                refine ⟨(j, a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hw, htC, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | conn w =>
              simp only [assign] at hk
              split_ifs at hk with hc hc2
              · obtain ⟨hw, hwa⟩ := hc
                subst w
                cases hk
                have htI : G.tail a ∉ It j' := fun h => (hdn2 j' _ hw h a ha).1 rfl
                have hh1 : G.head a ∉ Ic := fun h => hca a ha j' ⟨Or.inl hw, Or.inl h⟩
                have hh2 : G.head a ∉ It j' := fun h => hca a ha j' ⟨Or.inl hw, Or.inr h⟩
                have hb := hnb2 j' a ha (Or.inl (Or.inl hw))
                refine ⟨(j', a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hw, htI, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
              · obtain ⟨hw, hwa⟩ := hc2
                subst w
                cases hk
                have htI : G.head a ∉ It j' := fun h => (hdn2 j' _ hw h a ha).2 rfl
                have hh1 : G.tail a ∉ Ic := fun h => hca a ha j' ⟨Or.inl h, Or.inl hw⟩
                have hh2 : G.tail a ∉ It j' := fun h => hca a ha j' ⟨Or.inr h, Or.inl hw⟩
                have hb := hnb2 j' a ha (Or.inr (Or.inl hw))
                refine ⟨(j', a), by simp [touch], ?_, ?_⟩
                · intro m hm hmem
                  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; contradiction)
                · intro lab' h1 h2
                  simp only [F, hb, hw, htI, hh1, hh2, ha, h1, h2, if_true, if_false, hflip]
                  simp
                  try (intro hh; exact absurd ⟨hh, rfl⟩ hb)
            | arc b => simp [assign] at hk
        have hTmk : ∀ (i : Member V A M) (s : Sign), IsMember It Ic Jc i →
            ∃ Tf : Member V A M → M × A, ∀ k s', assign G It Ic Jc i s k = some s' →
              touch (Tf k).1 (Tf k).2 k ∧ (∀ m, touch (Tf k).1 (Tf k).2 m → IsMember It Ic Jc m → m = i ∨ m = k) ∧
              (∀ lab' : Member V A M → Option Sign, lab' i = some s → lab' k = some s' → F lab' (Tf k).1 (Tf k).2 = 0) := by
          intro i s hi
          have : ∀ k, ∃ p : M × A, ∀ s', assign G It Ic Jc i s k = some s' →
              touch p.1 p.2 k ∧ (∀ m, touch p.1 p.2 m → IsMember It Ic Jc m → m = i ∨ m = k) ∧
              (∀ lab' : Member V A M → Option Sign, lab' i = some s → lab' k = some s' → F lab' p.1 p.2 = 0) := by
            intro k
            cases h : assign G It Ic Jc i s k with
            | none => exact ⟨(j', i'), fun s' h' => by cases h'⟩
            | some s' =>
              obtain ⟨p, hp⟩ := hkey i s k s' hi h
              exact ⟨p, fun s'' h'' => by cases h''; exact hp⟩
          choose Tf hTf using this
          exact ⟨Tf, fun k s' h => hTf k s' h⟩
        have hGmono : ∀ lab lab' : Member V A M → Option Sign, (∀ m x, lab m = some x → lab' m = some x) →
            ∀ p, Good lab p → Good lab' p := by
          rintro lab lab' hext ⟨j, k⟩ ⟨hc, hF0, hcr⟩
          have hval : ∀ m, touch j k m → IsMember It Ic Jc m → val (lab' m) = val (lab m) := by
            intro m ht hm
            obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hc m ht hm)
            rw [hx, hext m x hx]
          refine ⟨fun m ht hm => ?_, ?_, ?_⟩
          · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hc m ht hm); rw [hext m x hx]; simp
          · have e : F lab' j k = F lab j k := by
              simp only [F]
              have e1 : (if G.tail k ∈ It j then val (lab' (.node (G.tail k) j)) else 0) =
                  (if G.tail k ∈ It j then val (lab (.node (G.tail k) j)) else 0) := by
                split_ifs with h
                · exact hval _ (Or.inl rfl) h
                · rfl
              have e2 : (if G.head k ∈ It j then val (lab' (.node (G.head k) j)) else 0) =
                  (if G.head k ∈ It j then val (lab (.node (G.head k) j)) else 0) := by
                split_ifs with h
                · exact hval _ (Or.inr (Or.inl rfl)) h
                · rfl
              have e3 : (if G.tail k ∈ Ic then val (lab' (.conn (G.tail k))) else 0) =
                  (if G.tail k ∈ Ic then val (lab (.conn (G.tail k))) else 0) := by
                split_ifs with h
                · exact hval _ (Or.inr (Or.inr (Or.inl rfl))) h
                · rfl
              have e4 : (if G.head k ∈ Ic then val (lab' (.conn (G.head k))) else 0) =
                  (if G.head k ∈ Ic then val (lab (.conn (G.head k))) else 0) := by
                split_ifs with h
                · exact hval _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
                · rfl
              have e5 : (if k ∈ Jc then val (lab' (.arc k)) else 0) =
                  (if k ∈ Jc then val (lab (.arc k)) else 0) := by
                split_ifs with h
                · exact hval _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
                · rfl
              rw [e1, e2, e3, e4, e5]
            exact e.trans hF0
          · rcases hcr with h | ⟨m, ht, hm, hl⟩
            · exact Or.inl h
            · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hl
              exact Or.inr ⟨m, ht, hm, by rw [hext m x hx]; simp⟩
        have hrep : ∀ (i : Member V A M) s v j, IsMember It Ic Jc i → v ∈ Ic →
            assign G It Ic Jc i s (.node v j) ≠ none → i = .conn v := by
          intro i s v j hi hv h
          cases i with
          | node w j2 =>
            simp only [assign] at h
            split_ifs at h with h1
            · obtain ⟨rfl, h2, h3⟩ := h1
              exact (hdn1 _ v hv h2 w (Or.inr hi) h3.symm).elim
            · exact absurd rfl h
          | conn w =>
            simp only [assign] at h
            split_ifs at h with h1 h2
            · rw [h1.2]
            · exact (hdn1 j v hv h2.1 w (Or.inl hi) h2.2.symm).elim
            · exact absurd rfl h
          | arc a =>
            simp only [assign] at h
            split_ifs at h with h1 h2
            · exact ((hdn2 j v hv h1.1 a hi).1 h1.2.symm).elim
            · exact ((hdn2 j v hv h2.1 a hi).2 h2.2.symm).elim
            · exact absurd rfl h
        let Inv : State V A M → Prop := fun st =>
          (∀ m, st.lab m ≠ none → IsMember It Ic Jc m) ∧
          (∀ m ∈ st.D, st.lab m ≠ none) ∧
          (∀ m s, st.lab m = some s → m ∉ st.D → ∀ k, assign G It Ic Jc m s k ≠ none → st.lab k ≠ none) ∧
          (∀ v j, v ∈ Ic → st.lab (.node v j) ≠ none → st.lab (.conn v) ≠ none) ∧
          Good st.lab (j', i') ∧
          ∃ τ : Member V A M → M × A,
            (∀ m1 m2, st.lab m1 ≠ none → st.lab m2 ≠ none → τ m1 = τ m2 → m1 = m2) ∧
            ∀ m, st.lab m ≠ none → Good st.lab (τ m) ∧ touch (τ m).1 (τ m).2 m
        have hstart : ∀ k s, StartRule G It Ic Jc i' j' σ k s → IsMember It Ic Jc k ∧ touch j' i' k ∧
            (∀ m, touch j' i' m → IsMember It Ic Jc m → m = k) ∧
            (∀ lab' : Member V A M → Option Sign, lab' k = some s → F lab' j' i' = 0) ∧
            (∀ v j, v ∈ Ic → k ≠ .node v j) := by
          intro k s hk
          rcases hk with ⟨rfl, hh, rfl⟩ | ⟨rfl, hh, rfl⟩ | ⟨rfl, hh, rfl⟩ | ⟨rfl, hh, rfl⟩ | ⟨rfl, hh, rfl⟩
          · have hf : i' ∉ Jc ∧ ¬(G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') := by
              rcases hbase' with ⟨_, _, h3⟩ | ⟨h1, ⟨_, h3⟩ | ⟨h2, _⟩⟩
              · exact absurd (Or.inr hh) h3
              · exact absurd (Or.inr hh) h3
              · exact ⟨h1, h2⟩
            have hJ := hf.1
            have htC : G.tail i' ∉ Ic := fun h => hf.2 (Or.inl h)
            have htI : G.tail i' ∉ It j' := fun h => hf.2 (Or.inr h)
            have hhC : G.head i' ∉ Ic := fun h => (hdn3 _ h hh).2 rfl
            refine ⟨hh, by simp [touch], ?_, ?_, ?_⟩
            · intro m hm hmem
              rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                first | rfl | (exfalso; contradiction)
            · intro lab' h1
              simp only [F, hJ, htC, htI, hhC, hh, h1, if_true, if_false, and_self]
              simp [val]
            · intro v j hv h; cases h; exact hhC hv
          · have hf : i' ∉ Jc ∧ ¬(G.head i' ∈ Ic ∨ G.head i' ∈ It j') := by
              rcases hbase' with ⟨_, h2, _⟩ | ⟨h1, ⟨_, h3⟩ | ⟨h2, _⟩⟩
              · exact absurd (Or.inl hh) h2
              · exact ⟨h1, h3⟩
              · exact absurd (Or.inl hh) h2
            have hJ := hf.1
            have hhC : G.head i' ∉ Ic := fun h => hf.2 (Or.inl h)
            have hhI : G.head i' ∉ It j' := fun h => hf.2 (Or.inr h)
            have htI : G.tail i' ∉ It j' := fun h => (hdn3 _ hh h).1 rfl
            refine ⟨hh, by simp [touch], ?_, ?_, ?_⟩
            · intro m hm hmem
              rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                first | rfl | (exfalso; contradiction)
            · intro lab' h1
              simp only [F, hJ, hhC, htI, hhI, hh, h1, if_true, if_false, and_self]
              simp [val]
            · intro v j hv h; cases h
          · have hf : ¬(G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') ∧ ¬(G.head i' ∈ Ic ∨ G.head i' ∈ It j') := by
              rcases hbase' with ⟨_, h2, h3⟩ | ⟨h1, _⟩
              · exact ⟨h2, h3⟩
              · exact absurd hh h1
            have htC : G.tail i' ∉ Ic := fun h => hf.1 (Or.inl h)
            have htI : G.tail i' ∉ It j' := fun h => hf.1 (Or.inr h)
            have hhC : G.head i' ∉ Ic := fun h => hf.2 (Or.inl h)
            have hhI : G.head i' ∉ It j' := fun h => hf.2 (Or.inr h)
            refine ⟨hh, by simp [touch], ?_, ?_, ?_⟩
            · intro m hm hmem
              rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                first | rfl | (exfalso; contradiction)
            · intro lab' h1
              simp only [F, htC, htI, hhC, hhI, hh, h1, if_true, if_false, and_self]
              simp [val]
            · intro v j hv h; cases h
          · have hf : i' ∉ Jc ∧ ¬(G.head i' ∈ Ic ∨ G.head i' ∈ It j') := by
              rcases hbase' with ⟨_, h2, _⟩ | ⟨h1, ⟨_, h3⟩ | ⟨h2, _⟩⟩
              · exact absurd (Or.inr hh) h2
              · exact ⟨h1, h3⟩
              · exact absurd (Or.inr hh) h2
            have hJ := hf.1
            have hhC : G.head i' ∉ Ic := fun h => hf.2 (Or.inl h)
            have hhI : G.head i' ∉ It j' := fun h => hf.2 (Or.inr h)
            have htC : G.tail i' ∉ Ic := fun h => (hdn3 _ h hh).1 rfl
            refine ⟨hh, by simp [touch], ?_, ?_, ?_⟩
            · intro m hm hmem
              rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                first | rfl | (exfalso; contradiction)
            · intro lab' h1
              simp only [F, hJ, hhC, htC, hhI, hh, h1, if_true, if_false, and_self, hflip]
              simp [val]
            · intro v j hv h; cases h; exact htC hv
          · have hf : i' ∉ Jc ∧ ¬(G.tail i' ∈ Ic ∨ G.tail i' ∈ It j') := by
              rcases hbase' with ⟨_, _, h3⟩ | ⟨h1, ⟨_, h3⟩ | ⟨h2, _⟩⟩
              · exact absurd (Or.inl hh) h3
              · exact absurd (Or.inl hh) h3
              · exact ⟨h1, h2⟩
            have hJ := hf.1
            have htC : G.tail i' ∉ Ic := fun h => hf.2 (Or.inl h)
            have htI : G.tail i' ∉ It j' := fun h => hf.2 (Or.inr h)
            have hhI : G.head i' ∉ It j' := fun h => (hdn3 _ hh h).2 rfl
            refine ⟨hh, by simp [touch], ?_, ?_, ?_⟩
            · intro m hm hmem
              rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp only [IsMember] at hmem <;>
                first | rfl | (exfalso; contradiction)
            · intro lab' h1
              simp only [F, hJ, htC, htI, hhI, hh, h1, if_true, if_false, and_self, hflip]
              simp [val]
            · intro v j hv h; cases h
        have hInit : ∀ st, InitState G It Ic Jc i' j' σ st → Inv st := by
          rintro st ⟨k, s, hk, hlab, hD⟩
          obtain ⟨hkm, hkt, hku, hkF, hkn⟩ := hstart k s hk
          have hl : ∀ m, st.lab m ≠ none → m = k := by
            intro m hm; rw [hlab] at hm; by_contra hne; simp [Function.update_of_ne hne] at hm
          have hlk : st.lab k = some s := by rw [hlab]; simp
          have hG : Good st.lab (j', i') := by
            refine ⟨fun m ht hmm => ?_, hkF _ hlk, Or.inl ⟨rfl, rfl⟩⟩
            rw [hku m ht hmm, hlk]; simp
          refine ⟨fun m hm => (hl m hm) ▸ hkm, ?_, ?_, ?_, hG, fun _ => (j', i'), ?_, ?_⟩
          · intro m hm; rw [hD] at hm; rw [Set.mem_singleton_iff.1 hm, hlk]; simp
          · intro m s' hm hmD; exfalso; apply hmD; rw [hD, hl m (by rw [hm]; simp)]; rfl
          · intro v j hv hn; exact ((hkn v j hv) (hl _ hn).symm).elim
          · intro m1 m2 h1 h2 _; rw [hl m1 h1, hl m2 h2]
          · intro m hm; rw [hl m hm]; exact ⟨hG, hkt⟩
        have hStep : ∀ st st', Inv st → Step G It Ic Jc st st' → Inv st' := by
          rintro st st' ⟨I1, I2, I3, I4, I5, τ, I6, I7⟩ ⟨i, hiD, s, hlab_i, hlab', hD'⟩
          have hext : ∀ m x, st.lab m = some x → st'.lab m = some x := by
            intro m x h; rw [hlab']; simp [h]
          have hnew : ∀ m, st.lab m = none → st'.lab m = assign G It Ic Jc i s m := by
            intro m h; rw [hlab']; simp [h]
          have hiM : IsMember It Ic Jc i := I1 i (by rw [hlab_i]; simp)
          obtain ⟨Tf, hTf⟩ := hTmk i s hiM
          have hlab'1 : ∀ m, st'.lab m ≠ none → st.lab m ≠ none ∨ (st.lab m = none ∧ assign G It Ic Jc i s m ≠ none) := by
            intro m hm
            by_cases h : st.lab m = none
            · right; exact ⟨h, by rw [← hnew m h]; exact hm⟩
            · left; exact h
          refine ⟨?_, ?_, ?_, ?_, hGmono _ _ hext _ I5,
            fun m => if st.lab m = none then Tf m else τ m, ?_, ?_⟩
          · intro m hm
            rcases hlab'1 m hm with h | ⟨_, h⟩
            · exact I1 m h
            · exact hamem i s m h
          · intro m hm
            rw [hD'] at hm
            rcases hm with ⟨hm1, _⟩ | ⟨hm1, hm2⟩
            · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (I2 m hm1)
              rw [hext m x hx]; simp
            · rw [hnew m hm1]; exact Option.isSome_iff_ne_none.1 hm2
          · intro m x hm hmD k hk
            by_cases hmi : m = i
            · subst hmi
              have : x = s := by rw [hext _ s hlab_i] at hm; exact (Option.some_inj.1 hm).symm
              subst this
              by_cases hk0 : st.lab k = none
              · rw [hnew k hk0]; exact hk
              · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hk0
                rw [hext k y hy]; simp
            · by_cases hm0 : st.lab m = none
              · exfalso; apply hmD; rw [hD']; right
                refine ⟨hm0, ?_⟩
                rw [← hnew m hm0, hm]; rfl
              · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hm0
                have : y = x := by rw [hext m y hy] at hm; exact Option.some_inj.1 hm
                subst this
                have hmD0 : m ∉ st.D := by
                  intro h; apply hmD; rw [hD']; left; exact ⟨h, hmi⟩
                obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (I3 m y hy hmD0 k hk)
                rw [hext k z hz]; simp
          · intro v j hv hn
            by_cases h0 : st.lab (.node v j) = none
            · rw [hnew _ h0] at hn
              rw [← hrep i s v j hiM hv hn, hext i s hlab_i]; simp
            · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (I4 v j hv h0)
              rw [hext _ z hz]; simp
          · intro m1 m2 h1 h2 he
            rcases hlab'1 m1 h1 with g1 | ⟨g1, g1'⟩ <;> rcases hlab'1 m2 h2 with g2 | ⟨g2, g2'⟩
            · simp only [g1, g2, if_false] at he; exact I6 m1 m2 g1 g2 he
            · simp only [g1, g2, if_false, if_true] at he
              obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 g2'
              have ht := (hTf m2 x hx).1
              rw [← he] at ht
              exact absurd g2 ((I7 m1 g1).1.1 m2 ht (hamem i s m2 g2'))
            · simp only [g1, g2, if_false, if_true] at he
              obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 g1'
              have ht := (hTf m1 x hx).1
              rw [he] at ht
              exact absurd g1 ((I7 m2 g2).1.1 m1 ht (hamem i s m1 g1'))
            · simp only [g1, g2, if_true] at he
              obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 g1'
              obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 g2'
              have ht := (hTf m1 x hx).1
              rw [he] at ht
              rcases (hTf m2 y hy).2.1 m1 ht (hamem i s m1 g1') with h | h
              · rw [h, hlab_i] at g1; cases g1
              · exact h
          · intro m hm
            rcases hlab'1 m hm with g | ⟨g, g'⟩
            · simp only [g, if_false]
              exact ⟨hGmono _ _ hext _ (I7 m g).1, (I7 m g).2⟩
            · simp only [g, if_true]
              obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 g'
              obtain ⟨ht, hu, hF0⟩ := hTf m x hx
              refine ⟨⟨fun m' ht' hm' => ?_, hF0 _ (hext i s hlab_i) (by rw [hnew m g, hx]),
                Or.inr ⟨m, ht, hamem i s m g', hm⟩⟩, ht⟩
              rcases hu m' ht' hm' with rfl | rfl
              · rw [hext _ s hlab_i]; simp
              · exact hm
        obtain ⟨st₀, hinit, hrt, hDf⟩ := hrun
        have hInv : Inv st := by
          clear hDf
          induction hrt with
          | refl => exact hInit _ hinit
          | tail _ h ih => exact hStep _ _ ih h
        obtain ⟨I1, I2, I3, I4, I5, τ, I6, I7⟩ := hInv
        have hcl : ∀ m k, st.lab m ≠ none → (∀ s, assign G It Ic Jc m s k ≠ none) → st.lab k ≠ none := by
          intro m k hm hk
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hm
          exact I3 m x hx (by rw [hDf]; simp) k (hk x)
        have hTS_TL : ∀ (j : M) (kk : Γ j), (∃ v ∈ (T j kk).verts, st.lab (.node v j) ≠ none) →
            ∀ v ∈ (T j kk).verts, st.lab (.node v j) ≠ none := by
          rintro j kk ⟨v0, hv0, hl0⟩ v hv
          refine hind (T j kk) (hTree j kk).isConnected (fun x => st.lab (.node x j) ≠ none) ?_ v0 hv0 v hv hl0
          intro x y hxy hx
          exact hcl _ _ hx (fun s => hA1 x y j s ((hCover j y).2 ⟨kk, (T j kk).edge_vert hxy.symm⟩) ((T j kk).adj_sub hxy))
        have hchain : ∀ (l : List V) (a : V), (∀ v ∈ a :: l, v ∈ Ic) → (a :: l).IsChain G.underlying.Adj →
            (st.lab (.conn a) ≠ none ↔ st.lab (.conn ((a :: l).getLast (List.cons_ne_nil _ _))) ≠ none) := by
          intro l
          induction l with
          | nil => intro a _ _; simp
          | cons b l ih =>
            intro a hall hch
            rw [List.isChain_cons_cons] at hch
            have hb : b ∈ Ic := hall b (by simp)
            have ha : a ∈ Ic := hall a (by simp)
            have e := ih b (fun v hv => hall v (List.mem_cons_of_mem _ hv)) hch.2
            rw [List.getLast_cons_cons, ← e]
            exact ⟨fun h => hcl _ _ h (fun s => hA5 a b s hb hch.1),
              fun h => hcl _ _ h (fun s => hA5 b a s ha hch.1.symm)⟩
        have hvlink : ∀ b c : (Σ j, Γ j), VLink G (Ic : Set V) (Jc : Set A) (T b.1 b.2).verts (T c.1 c.2).verts →
            ((∀ v ∈ (T c.1 c.2).verts, st.lab (.node v c.1) ≠ none) → ∃ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none) ∧
            ((∀ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none) → ∃ v ∈ (T c.1 c.2).verts, st.lab (.node v c.1) ≠ none) := by
          rintro ⟨jb, kb⟩ ⟨jc, kc⟩ hl
          have memb : ∀ v, v ∈ (T jb kb).verts → v ∈ It jb := fun v h => (hCover jb v).2 ⟨kb, h⟩
          have memc : ∀ v, v ∈ (T jc kc).verts → v ∈ It jc := fun v h => (hCover jc v).2 ⟨kc, h⟩
          rcases hl with ⟨a, ha, hb, hc⟩ | ⟨v1, rest, hall, hch, hfirst, w, hw, hlast⟩
          · have ha' : a ∈ Jc := ha
            have key : ∀ (j1 j2 : M) (S1 S2 : Set V), (∀ v, v ∈ S1 → v ∈ It j1) → (∀ v, v ∈ S2 → v ∈ It j2) →
                ArcIncToSet G a S1 → ArcIncToSet G a S2 → (∀ v ∈ S1, st.lab (.node v j1) ≠ none) →
                ∃ v ∈ S2, st.lab (.node v j2) ≠ none := by
              intro j1 j2 S1 S2 m1 m2 h1 h2 hL
              have hLa : st.lab (.arc a) ≠ none := by
                rcases h1 with h | h
                · exact hcl _ _ (hL _ h) (fun s => hA3 _ a j1 s ha' (Or.inl rfl))
                · exact hcl _ _ (hL _ h) (fun s => hA3 _ a j1 s ha' (Or.inr rfl))
              rcases h2 with h | h
              · exact ⟨_, h, hcl _ _ hLa (fun s => hA7 a _ j2 s (m2 _ h) (Or.inl rfl))⟩
              · exact ⟨_, h, hcl _ _ hLa (fun s => hA7 a _ j2 s (m2 _ h) (Or.inr rfl))⟩
            exact ⟨key jc jb _ _ memc memb hc hb, key jb jc _ _ memb memc hb hc⟩
          · have hall' : ∀ v ∈ v1 :: rest, v ∈ Ic := fun v h => hall v h
            have e := hchain rest v1 hall' hch
            have hv1 : v1 ∈ Ic := hall' v1 (by simp)
            have hlastI : (v1 :: rest).getLast (List.cons_ne_nil _ _) ∈ Ic := hall' _ (List.getLast_mem _)
            constructor
            · intro hL
              have h1 : st.lab (.conn ((v1 :: rest).getLast (List.cons_ne_nil _ _))) ≠ none :=
                hcl _ _ (hL w hw) (fun s => hA2 _ _ jc s hlastI hlast.symm)
              have h2 := e.2 h1
              rcases hfirst with ⟨x, hx, hadjx⟩ | hx
              · exact ⟨x, hx, hcl _ _ h2 (fun s => hA4 v1 x jb s (memb x hx) (Or.inr hadjx))⟩
              · exact ⟨v1, hx, hcl _ _ h2 (fun s => hA4 v1 v1 jb s (memb v1 hx) (Or.inl rfl))⟩
            · intro hL
              have h2 : st.lab (.conn v1) ≠ none := by
                rcases hfirst with ⟨x, hx, hadjx⟩ | hx
                · exact hcl _ _ (hL x hx) (fun s => hA2 x v1 jb s hv1 hadjx.symm)
                · exact I4 v1 jb hv1 (hL v1 hx)
              exact ⟨w, hw, hcl _ _ (e.1 h2) (fun s => hA4 _ w jc s (memc w hw) (Or.inr hlast))⟩
        obtain ⟨e, he⟩ := hVconn
        have hall_tree : (∃ b : (Σ j, Γ j), ∃ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none) →
            ∀ b : (Σ j, Γ j), ∀ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none := by
          rintro ⟨b1, hb1⟩
          have hdown : ∀ n, ∀ b : (Σ j, Γ j), (e b).val = n → (∃ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none) →
              ∃ b0 : (Σ j, Γ j), (e b0).val = 0 ∧ ∃ v ∈ (T b0.1 b0.2).verts, st.lab (.node v b0.1) ≠ none := by
            intro n
            induction n using Nat.strong_induction_on with
            | _ n ih =>
              intro b hbn hTS
              by_cases h0 : n = 0
              · exact ⟨b, hbn.trans h0, hTS⟩
              · obtain ⟨c, hc, hl⟩ := he b (by omega)
                exact ih _ (by rw [← hbn]; exact hc) c rfl ((hvlink b c hl).2 (hTS_TL b.1 b.2 hTS))
          obtain ⟨b0, hb0, hTS0⟩ := hdown _ b1 rfl hb1
          have hup : ∀ n, ∀ b : (Σ j, Γ j), (e b).val = n → ∀ v ∈ (T b.1 b.2).verts, st.lab (.node v b.1) ≠ none := by
            intro n
            induction n using Nat.strong_induction_on with
            | _ n ih =>
              intro b hbn
              by_cases h0 : n = 0
              · have : b = b0 := e.injective (Fin.ext (by rw [hbn, h0, hb0]))
                subst this
                exact hTS_TL _ _ hTS0
              · obtain ⟨c, hc, hl⟩ := he b (by omega)
                exact hTS_TL _ _ ((hvlink b c hl).1 (ih _ (by rw [← hbn]; exact hc) c rfl))
          exact fun b => hup _ b rfl
        have hstartU : ∃ x, (x ∈ Ic ∧ st.lab (.conn x) ≠ none) ∨ (∃ j, x ∈ It j ∧ st.lab (.node x j) ≠ none) := by
          have hc := I5.1
          rcases hbase' with ⟨h1, _, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h2⟩⟩
          · have hLa : st.lab (.arc i') ≠ none := hc _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1
            rcases hArcU i' h1 with h | h
            · rcases (hU _).1 (by rw [hT0v]; exact h) with h' | ⟨j, h'⟩
              · exact ⟨_, Or.inl ⟨h', hcl _ _ hLa (fun s => hA8 i' _ s h' (Or.inl rfl))⟩⟩
              · exact ⟨_, Or.inr ⟨j, h', hcl _ _ hLa (fun s => hA7 i' _ j s h' (Or.inl rfl))⟩⟩
            · rcases (hU _).1 (by rw [hT0v]; exact h) with h' | ⟨j, h'⟩
              · exact ⟨_, Or.inl ⟨h', hcl _ _ hLa (fun s => hA8 i' _ s h' (Or.inr rfl))⟩⟩
              · exact ⟨_, Or.inr ⟨j, h', hcl _ _ hLa (fun s => hA7 i' _ j s h' (Or.inr rfl))⟩⟩
          · rcases h2 with h | h
            · exact ⟨_, Or.inl ⟨h, hc _ (Or.inr (Or.inr (Or.inl rfl))) h⟩⟩
            · exact ⟨_, Or.inr ⟨j', h, hc _ (Or.inl rfl) h⟩⟩
          · rcases h2 with h | h
            · exact ⟨_, Or.inl ⟨h, hc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h⟩⟩
            · exact ⟨_, Or.inr ⟨j', h, hc _ (Or.inr (Or.inl rfl)) h⟩⟩
        have hsomeNode : (∃ j v, v ∈ It j) → ∃ j v, v ∈ It j ∧ st.lab (.node v j) ≠ none := by
          rintro ⟨j0, v0, hv0⟩
          by_contra hno
          have hno' : ∀ j v, v ∈ It j → st.lab (.node v j) ≠ none → False := fun j v h1 h2 => hno ⟨j, v, h1, h2⟩
          obtain ⟨x, hx⟩ := hstartU
          rcases hx with ⟨hx1, hx2⟩ | ⟨j, hx1, hx2⟩
          · have hP := hind T₀ hT0t.isConnected (fun x => x ∈ Ic ∧ st.lab (.conn x) ≠ none) (by
              intro a b hab ha
              rcases (hU b).1 (T₀.edge_vert hab.symm) with hb | ⟨j, hb⟩
              · exact ⟨hb, hcl _ _ ha.2 (fun s => hA5 a b s hb (T₀.adj_sub hab))⟩
              · exact (hno' j b hb (hcl _ _ ha.2 (fun s => hA4 a b j s hb (Or.inr (T₀.adj_sub hab))))).elim)
              x ((hU x).2 (Or.inl hx1)) v0 ((hU v0).2 (Or.inr ⟨j0, hv0⟩)) ⟨hx1, hx2⟩
            exact hno' j0 v0 hv0 (hcl _ _ hP.2 (fun s => hA4 v0 v0 j0 s hv0 (Or.inl rfl)))
          · exact hno' j x hx1 hx2
        have hallNode : ∀ j v, v ∈ It j → st.lab (.node v j) ≠ none := by
          intro j v hv
          obtain ⟨j1, v1, hv1, hl1⟩ := hsomeNode ⟨j, v, hv⟩
          obtain ⟨k1, hk1⟩ := (hCover j1 v1).1 hv1
          obtain ⟨k2, hk2⟩ := (hCover j v).1 hv
          exact hall_tree ⟨⟨j1, k1⟩, v1, hk1, hl1⟩ ⟨j, k2⟩ v hk2
        have hallConn : ∀ v ∈ Ic, st.lab (.conn v) ≠ none := by
          intro v hv
          obtain ⟨x, hx⟩ := hstartU
          have hxU : x ∈ T₀.verts := by
            rcases hx with ⟨hx1, _⟩ | ⟨j, hx1, _⟩
            · exact (hU x).2 (Or.inl hx1)
            · exact (hU x).2 (Or.inr ⟨j, hx1⟩)
          have hPx : x ∈ Ic → st.lab (.conn x) ≠ none := by
            intro hxI
            rcases hx with ⟨_, hx2⟩ | ⟨j, _, hx2⟩
            · exact hx2
            · exact I4 x j hxI hx2
          refine hind T₀ hT0t.isConnected (fun x => x ∈ Ic → st.lab (.conn x) ≠ none) ?_ x hxU v
            ((hU v).2 (Or.inl hv)) hPx hv
          intro a b hab ha hb
          rcases (hU a).1 (T₀.edge_vert hab) with ha' | ⟨j, ha'⟩
          · exact hcl _ _ (ha ha') (fun s => hA5 a b s hb (T₀.adj_sub hab))
          · exact hcl _ _ (hallNode j a ha') (fun s => hA2 a b j s hb (T₀.adj_sub hab))
        have hallArc : ∀ a ∈ Jc, st.lab (.arc a) ≠ none := by
          intro a ha
          rcases hArcU a ha with h | h
          · rcases (hU _).1 (by rw [hT0v]; exact h) with h' | ⟨j, h'⟩
            · exact hcl _ _ (hallConn _ h') (fun s => hA6 _ a s ha (Or.inl rfl))
            · exact hcl _ _ (hallNode j _ h') (fun s => hA3 _ a j s ha (Or.inl rfl))
          · rcases (hU _).1 (by rw [hT0v]; exact h) with h' | ⟨j, h'⟩
            · exact hcl _ _ (hallConn _ h') (fun s => hA6 _ a s ha (Or.inr rfl))
            · exact hcl _ _ (hallNode j _ h') (fun s => hA3 _ a j s ha (Or.inr rfl))
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | node v j => exact hallNode j v hk
          | conn v => exact hallConn v hk
          | arc a => exact hallArc a hk
        have hrw : ∀ (X : Finset V) (p : V × Sign), p ∈ rowsWith .pos X ∪ rowsWith .neg X ↔ p.1 ∈ X := by
          rintro X ⟨v, s⟩; cases s <;> simp [rowsWith]
        have hsum : ∀ (X : Finset V) (f : V → Option Sign) (x : V),
            ∑ p ∈ (rowsWith .pos X ∪ rowsWith .neg X).filter (fun p => f p.1 = some p.2),
              p.2.toReal * (if x = p.1 then 1 else 0) = if x ∈ X then val (f x) else 0 := by
          intro X f x
          by_cases hx : x ∈ X
          · rw [if_pos hx]
            cases hf : f x with
            | none =>
              apply Finset.sum_eq_zero
              intro q hq
              rw [Finset.mem_filter] at hq
              rw [if_neg]; · simp
              intro h; rw [← h, hf] at hq; exact absurd hq.2 (by simp)
            | some s =>
              rw [Finset.sum_eq_single (x, s)]
              · simp [val]
              · intro q hq hne
                rw [Finset.mem_filter] at hq
                rw [if_neg]; · simp
                intro h; apply hne
                rcases q with ⟨q1, q2⟩
                simp only at h hq ⊢
                rw [← h, hf] at hq
                rw [← h, ← Option.some_inj.1 hq.2]
              · intro h; exfalso; apply h
                rw [Finset.mem_filter, hrw]; exact ⟨hx, hf⟩
          · rw [if_neg hx]
            apply Finset.sum_eq_zero
            intro q hq
            rw [Finset.mem_filter, hrw] at hq
            rw [if_neg]; · simp
            intro h; exact hx (h ▸ hq.1)
        have hmemI : ∀ j p, p ∈ alg1I It st j ↔ p.1 ∈ It j ∧ st.lab (.node p.1 j) = some p.2 := by
          intro j p; simp only [alg1I, Finset.mem_filter, hrw]
        have hmemC : ∀ p, p ∈ alg1Ibar Ic st ↔ p.1 ∈ Ic ∧ st.lab (.conn p.1) = some p.2 := by
          intro p; simp only [alg1Ibar, Finset.mem_filter, hrw]
        have hsumI : ∀ j k, ∑ t ∈ alg1I It st j, G.incRow t k =
            (if G.tail k ∈ It j then val (st.lab (.node (G.tail k) j)) else 0) -
            (if G.head k ∈ It j then val (st.lab (.node (G.head k) j)) else 0) := by
          intro j k
          simp only [alg1I, Network.incRow, mul_sub, Finset.sum_sub_distrib]
          rw [hsum (It j) (fun v => st.lab (.node v j)), hsum (It j) (fun v => st.lab (.node v j))]
        have hsumC : ∀ k, ∑ t ∈ alg1Ibar Ic st, G.incRow t k =
            (if G.tail k ∈ Ic then val (st.lab (.conn (G.tail k))) else 0) -
            (if G.head k ∈ Ic then val (st.lab (.conn (G.head k))) else 0) := by
          intro k
          simp only [alg1Ibar, Network.incRow, mul_sub, Finset.sum_sub_distrib]
          rw [hsum Ic (fun v => st.lab (.conn v)), hsum Ic (fun v => st.lab (.conn v))]
        have hJJ : ∀ k, (if k ∈ alg1J Jc st then (1:ℝ) else 0) - (if k ∈ alg1Jbar Jc st then (1:ℝ) else 0) =
            if k ∈ Jc then val (st.lab (.arc k)) else 0 := by
          intro k
          by_cases hk : k ∈ Jc
          · cases h : st.lab (.arc k) with
            | none => simp [alg1J, alg1Jbar, h, hk, val]
            | some s => cases s <;> simp [alg1J, alg1Jbar, h, hk, val, Sign.toReal]
          · simp [alg1J, alg1Jbar, hk]
        have haggF : ∀ j k, aggCoef G.incRow i' j' σ (alg1I It st) (alg1Ibar Ic st) (alg1J Jc st)
            (alg1Jbar Jc st) (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) j k = F st.lab j k := by
          intro j k
          simp only [aggCoef, one_mul, F]
          rw [hsumI, hsumC, ← hJJ]
          generalize (if k = i' ∧ j = j' then σ.toReal else 0) = b
          generalize (if G.tail k ∈ It j then val (st.lab (.node (G.tail k) j)) else 0) = b1
          generalize (if G.head k ∈ It j then val (st.lab (.node (G.head k) j)) else 0) = b2
          generalize (if G.tail k ∈ Ic then val (st.lab (.conn (G.tail k))) else 0) = b3
          generalize (if G.head k ∈ Ic then val (st.lab (.conn (G.head k))) else 0) = b4
          generalize (if k ∈ alg1J Jc st then (1:ℝ) else 0) = b5
          generalize (if k ∈ alg1Jbar Jc st then (1:ℝ) else 0) = b6
          ring
        have hEne : ∀ k v s, (G.tail k = v ∨ G.head k = v) → G.incRow (v, s) k ≠ 0 := by
          intro k v s h
          have h1 := G.loopless k
          have h2 := (G.loopless k).symm
          rcases h with rfl | rfl <;> cases s <;> simp [Network.incRow, Sign.toReal, h1, h2]
        have hGoodC : ∀ p : M × A, Good st.lab p → IsCancelled G.incRow i' j' σ (alg1I It st) (alg1Ibar Ic st)
            (alg1J Jc st) (alg1Jbar Jc st) (fun _ _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) p.1 p.2 := by
          rintro ⟨j, k⟩ ⟨_, hF0, hcr⟩
          refine ⟨?_, (haggF j k).trans hF0⟩
          rcases hcr with h | ⟨m, ht, hmem, hl⟩
          · exact Or.inl h
          obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hl
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨(G.tail k, s), (hmemI j _).2 ⟨hmem, hs⟩, by
              rw [one_mul]; exact hEne k _ s (Or.inl rfl)⟩)
          · exact Or.inr (Or.inl ⟨(G.head k, s), (hmemI j _).2 ⟨hmem, hs⟩, by
              rw [one_mul]; exact hEne k _ s (Or.inr rfl)⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨(G.tail k, s), (hmemC _).2 ⟨hmem, hs⟩, by
              rw [one_mul]; exact hEne k _ s (Or.inl rfl)⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨(G.head k, s), (hmemC _).2 ⟨hmem, hs⟩, by
              rw [one_mul]; exact hEne k _ s (Or.inr rfl)⟩))
          · cases s
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.2 ⟨hmem, hs⟩, one_ne_zero⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨hmem, hs⟩, one_ne_zero⟩)))
        have hnoAll : ∀ v ∈ Ic, ¬ ∀ j, v ∈ It j := by
          intro v hv hall
          have hi := hdn3 v hv (hall j')
          have hvU : v ∈ T₀.verts := (hU v).2 (Or.inl hv)
          have : ∃ x ∈ T₀.verts, x ≠ v := by
            rcases hbase' with ⟨h1, _, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h2⟩⟩
            · rcases hArcU i' h1 with h | h
              · exact ⟨_, by rw [hT0v]; exact h, hi.1⟩
              · exact ⟨_, by rw [hT0v]; exact h, hi.2⟩
            · exact ⟨_, (hU _).2 (h2.elim Or.inl (fun h => Or.inr ⟨j', h⟩)), hi.1⟩
            · exact ⟨_, (hU _).2 (h2.elim Or.inl (fun h => Or.inr ⟨j', h⟩)), hi.2⟩
          obtain ⟨x, hx, hne⟩ := this
          obtain ⟨y, hyU, hy⟩ := hnbr v hvU x hx hne
          rcases (hU y).1 hyU with h | ⟨j, h⟩
          · exact hdn1 j' v hv (hall j') y (Or.inl h) hy
          · exact hdn1 j v hv (hall j) y (Or.inr h) hy
        have hdisjJ : Disjoint (alg1J Jc st) (alg1Jbar Jc st) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          rw [alg1J, Finset.mem_filter] at h1
          rw [alg1Jbar, Finset.mem_filter] at h2
          rw [h1.2] at h2; cases h2.2
        refine ⟨?_, hdisjJ, fun _ _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
          fun _ _ _ => zero_le_one, fun _ _ => zero_le_one, fun _ _ => zero_le_one, fun _ _ => zero_le_one, ?_, ?_⟩
        · rintro ⟨v, s⟩ ht hall
          rw [hmemC] at ht
          exact hnoAll v ht.1 (fun j => ((hmemI j _).1 (hall j)).1)
        · unfold CondC1
          let W : Finset ((Σ _ : M, V × Sign) ⊕ ((V × Sign) ⊕ A)) :=
            (Finset.univ.sigma (fun j => alg1I It st j)).disjSum
              ((alg1Ibar Ic st).disjSum (alg1J Jc st ∪ alg1Jbar Jc st))
          let g : ((Σ _ : M, V × Sign) ⊕ ((V × Sign) ⊕ A)) → Member V A M :=
            Sum.elim (fun x => .node x.2.1 x.1) (Sum.elim (fun t => .conn t.1) (fun a => .arc a))
          have hWl : ∀ w ∈ W, st.lab (g w) = some (match w with
              | .inl x => x.2.2 | .inr (.inl t) => t.2 | .inr (.inr a) => if a ∈ alg1J Jc st then .pos else .neg) := by
            intro w hw
            rcases w with ⟨j, v, s⟩ | ⟨v, s⟩ | a
            · simp only [W, Finset.inl_mem_disjSum, Finset.mem_sigma] at hw
              exact ((hmemI j _).1 hw.2).2
            · simp only [W, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum] at hw
              exact ((hmemC _).1 hw).2
            · simp only [W, Finset.inr_mem_disjSum, Finset.mem_union] at hw
              rcases hw with h | h
              · simp only [g, Sum.elim_inr, if_pos h]; exact (Finset.mem_filter.1 h).2
              · have h' : a ∉ alg1J Jc st := Finset.disjoint_right.1 hdisjJ h
                simp only [g, Sum.elim_inr, if_neg h']; exact (Finset.mem_filter.1 h).2
          have hWl' : ∀ w ∈ W, st.lab (g w) ≠ none := by
            intro w hw; rw [hWl w hw]; simp
          have hginj : Set.InjOn g W := by
            intro w1 hw1 w2 hw2 he
            have l1 := hWl w1 hw1
            have l2 := hWl w2 hw2
            rcases w1 with ⟨j1, v1, s1⟩ | ⟨v1, s1⟩ | a1 <;> rcases w2 with ⟨j2, v2, s2⟩ | ⟨v2, s2⟩ | a2 <;>
              simp only [g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Member.node.injEq, Member.conn.injEq,
                Member.arc.injEq] at he
            · obtain ⟨rfl, rfl⟩ := he
              have h := l1.symm.trans l2
              simp only [Option.some_inj] at h
              rw [h]
            · subst he
              have h := l1.symm.trans l2
              simp only [Option.some_inj] at h
              rw [h]
            · subst he; rfl
          have hhinj : Set.InjOn (τ ∘ g) W := by
            intro w1 hw1 w2 hw2 he
            exact hginj hw1 hw2 (I6 _ _ (hWl' w1 hw1) (hWl' w2 hw2) he)
          have hsub : (τ ∘ g) '' (W : Set _) ⊆ {p : M × A | IsCancelled G.incRow i' j' σ (alg1I It st)
              (alg1Ibar Ic st) (alg1J Jc st) (alg1Jbar Jc st) (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
              (fun _ => 1) p.1 p.2} := by
            rintro _ ⟨w, hw, rfl⟩
            exact hGoodC _ (I7 _ (hWl' w hw)).1
          have hcard : W.card = (∑ j, (alg1I It st j).card) + (alg1Ibar Ic st).card +
              (alg1J Jc st).card + (alg1Jbar Jc st).card := by
            simp only [W, Finset.card_disjSum, Finset.card_sigma, Finset.card_union_of_disjoint hdisjJ]
            ring
          rw [← hcard, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injOn hhinj]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        · intro _
          refine ⟨hGoodC _ I5, ?_, ?_, ?_, ?_⟩
          · rintro j ⟨v, s⟩ ht
            have hl := (hmemI j _).1 ht
            have hG := I7 (.node v j) (by rw [hl.2]; simp)
            obtain ⟨hGd, htc⟩ := hG
            rcases htc with h | h | h | h | h <;>
              simp only [reduceCtorEq, Member.node.injEq] at h
            · obtain ⟨h1, h2⟩ := h
              refine ⟨(τ (.node v j)).2, by rw [one_mul]; exact hEne _ _ _ (Or.inl h1.symm), ?_⟩
              have := hGoodC _ hGd; rw [← h2] at this; exact this
            · obtain ⟨h1, h2⟩ := h
              refine ⟨(τ (.node v j)).2, by rw [one_mul]; exact hEne _ _ _ (Or.inr h1.symm), ?_⟩
              have := hGoodC _ hGd; rw [← h2] at this; exact this
          · rintro ⟨v, s⟩ ht
            have hl := (hmemC _).1 ht
            have hG := I7 (.conn v) (by rw [hl.2]; simp)
            obtain ⟨hGd, htc⟩ := hG
            rcases htc with h | h | h | h | h <;>
              simp only [reduceCtorEq, Member.conn.injEq] at h
            · exact ⟨(τ (.conn v)).1, (τ (.conn v)).2, by rw [one_mul]; exact hEne _ _ _ (Or.inl h.symm),
                hGoodC _ hGd⟩
            · exact ⟨(τ (.conn v)).1, (τ (.conn v)).2, by rw [one_mul]; exact hEne _ _ _ (Or.inr h.symm),
                hGoodC _ hGd⟩
          · intro a ha
            have hl := (Finset.mem_filter.1 ha).2
            have hG := I7 (.arc a) (by rw [hl]; simp)
            obtain ⟨hGd, htc⟩ := hG
            rcases htc with h | h | h | h | h <;>
              simp only [reduceCtorEq, Member.arc.injEq] at h
            refine ⟨one_ne_zero, (τ (.arc a)).1, ?_⟩
            have := hGoodC _ hGd; rw [← h] at this; exact this
          · intro a ha
            have hl := (Finset.mem_filter.1 ha).2
            have hG := I7 (.arc a) (by rw [hl]; simp)
            obtain ⟨hGd, htc⟩ := hG
            rcases htc with h | h | h | h | h <;>
              simp only [reduceCtorEq, Member.arc.injEq] at h
            refine ⟨one_ne_zero, (τ (.arc a)).1, ?_⟩
            have := hGoodC _ hGd; rw [← h] at this; exact this
