-- Prove2me | solution 1 for MinDegST.AddOne.lemma_16_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:35:47.214951+00:00
-- url     : https://prove2.me/submissions/2b442661-00f7-4c4f-abcc-6d03f0cac465

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_e6.hex_ab.Def_MinDegST_AddOne_PathEncoding

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.Dev.L165

variable {n : ℕ}

def Conn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  classical
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : Conn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : Conn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : Conn F S := by
  classical
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_verts (F : SimpleGraph (Fin n)) (μ : Molecule n) : Conn F (μ.verts F) := by
  cases μ with
  | normal x y =>
    exact conn_reach F (F.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _) x _ (fun v => by simp [Molecule.verts])
  | special r =>
    exact conn_reach F F le_rfl r _ (fun v => by simp [Molecule.verts])

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (x y : Fin n) : F.IsAcyclic → Conn F (pathVerts F x y) := by
  classical
  intro hF u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

def Inv (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) (Q : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ Q, R ⊆ T ∧ Conn F R ∧ R.Nonempty) ∧
  (∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') ∧
  (∀ u ∈ T, Slack k F u → ∃ R ∈ Q, u ∈ R)

lemma inv_init (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) :
    Inv F k T (regionInit k F T) := by
  classical
  have hm : ∀ R, R ∈ regionInit k F T ↔ ∃ u, (u ∈ T ∧ Slack k F u) ∧ {u} = R := by
    intro R; simp [regionInit]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := (hm R).1 hR
    refine ⟨by simpa using hu, ?_, Finset.singleton_nonempty u⟩
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst a; subst b
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro R hR R' hR' a ha ha'
    obtain ⟨u, _, rfl⟩ := (hm R).1 hR
    obtain ⟨u', _, rfl⟩ := (hm R').1 hR'
    rw [Finset.mem_singleton] at ha ha'
    rw [← ha, ← ha']
  · intro u hu hs
    exact ⟨{u}, (hm _).2 ⟨u, ⟨hu, hs⟩, rfl⟩, by simp⟩

lemma inv_step {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {T : Finset (Fin n)}
    (hT : Conn F T) {Q Q' : Finset (Finset (Fin n))} (h : Inv F k T Q) (hs : RegionStep G F Q Q') :
    Inv F k T Q' := by
  classical
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := hs
  obtain ⟨hA, hB, hC⟩ := h
  have hxT : x ∈ T := (hA R1 h1).1 hx
  have hyT : y ∈ T := (hA R2 h2).1 hy
  set P := pathVerts F x y with hP
  set U := (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P with hU
  have hPT : P ⊆ T := pathVerts_sub_conn hF hT hxT hyT
  have hPc : Conn F P := conn_pathVerts x y hF
  have hxP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact mem_pathVerts.2 ⟨(q.toPath : F.Walk x y), q.toPath.2, SimpleGraph.Walk.start_mem_support _⟩
  have hmemU : ∀ a, a ∈ U ↔ (∃ R ∈ Q, (R ∩ P).Nonempty ∧ a ∈ R) ∨ a ∈ P := by
    intro a
    simp only [hU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro (⟨R, ⟨h1, h2⟩, h3⟩ | h)
      exacts [Or.inl ⟨R, h1, h2, h3⟩, Or.inr h]
    · rintro (⟨R, h1, h2, h3⟩ | h)
      exacts [Or.inl ⟨R, ⟨h1, h2⟩, h3⟩, Or.inr h]
  have hUc : Conn F U := by
    refine conn_of_center x (fun u hu => ?_)
    have fromP : ∀ b ∈ P, ∃ p : F.Walk b x, ∀ a ∈ p.support, a ∈ U := by
      intro b hb
      obtain ⟨p, hp⟩ := hPc b hb x hxP
      exact ⟨p, fun a ha => (hmemU a).2 (Or.inr (hp a ha))⟩
    rcases (hmemU u).1 hu with ⟨R, hR, hne, huR⟩ | huP
    · obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_inter] at hb
      obtain ⟨p, hp⟩ := (hA R hR).2.1 u huR b hb.1
      obtain ⟨q, hq⟩ := fromP b hb.2
      refine ⟨p.append q, fun a ha => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 ha with ha | ha
      · exact (hmemU a).2 (Or.inl ⟨R, hR, ⟨b, Finset.mem_inter.2 hb⟩, hp a ha⟩)
      · exact hq a ha
    · exact fromP u huP
  have hUT : U ⊆ T := by
    intro a ha
    rcases (hmemU a).1 ha with ⟨R, hR, _, haR⟩ | haP
    exacts [(hA R hR).1 haR, hPT haP]
  have hdis : ∀ R ∈ Q, ¬ (R ∩ P).Nonempty → ∀ a ∈ U, a ∈ R → False := by
    intro R hR hne a haU haR
    rcases (hmemU a).1 haU with ⟨R', hR', hne', haR'⟩ | haP
    · have := hB R' hR' R hR a haR' haR
      exact hne (this ▸ hne')
    · exact hne ⟨a, Finset.mem_inter.2 ⟨haR, haP⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    · exact ⟨hUT, hUc, ⟨x, (hmemU x).2 (Or.inr hxP)⟩⟩
    · exact hA R (Finset.mem_filter.1 hR).1
  · intro R hR R' hR' a ha ha'
    rcases Finset.mem_insert.1 hR with h | h <;> rcases Finset.mem_insert.1 hR' with h' | h'
    · rw [h, h']
    · rw [h] at ha
      exact (hdis R' (Finset.mem_filter.1 h').1 (Finset.mem_filter.1 h').2 a ha ha').elim
    · rw [h'] at ha'
      exact (hdis R (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2 a ha' ha).elim
    · exact hB R (Finset.mem_filter.1 h).1 R' (Finset.mem_filter.1 h').1 a ha ha'
  · intro u hu hs
    obtain ⟨R, hR, huR⟩ := hC u hu hs
    by_cases hne : (R ∩ P).Nonempty
    · exact ⟨U, Finset.mem_insert_self _ _, (hmemU u).2 (Or.inl ⟨R, hR, hne, huR⟩)⟩
    · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, hne⟩), huR⟩

structure RegFacts (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) : Prop where
  mol : ∀ R ∈ Q, ∃ μ ∈ M, R ⊆ μ.verts F
  conn : ∀ R ∈ Q, Conn F R
  nonempty : ∀ R ∈ Q, R.Nonempty
  disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R'
  slack : ∀ μ ∈ M, ∀ u ∈ μ.verts F, Slack k F u → ∃ R ∈ Q, u ∈ R

lemma regFacts {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (hM : IsMolDecomp F M) (h : IsRegionsOf G F k M Q) :
    RegFacts F k M Q := by
  classical
  obtain ⟨Qm, hQm, rfl⟩ := h
  have hinv : ∀ μ ∈ M, Inv F k (μ.verts F) (Qm μ) := by
    intro μ hμ
    have h := (hQm μ hμ).1
    generalize Qm μ = Z at h ⊢
    induction h with
    | refl => exact inv_init _ _ _
    | tail _ hs ih => exact inv_step hF (conn_verts F μ) ih hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ⟨μ, hμ, ((hinv μ hμ).1 R h).1⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.1
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.2
  · intro R hR R' hR' a ha ha'
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    obtain ⟨ν, hν, h'⟩ := Finset.mem_biUnion.1 hR'
    have hμν : μ = ν := by
      by_contra hne
      exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne)
        (((hinv μ hμ).1 R h).1 ha) (((hinv ν hν).1 R' h').1 ha')
    subst hμν
    exact (hinv μ hμ).2.1 R h R' h' a ha ha'
  · intro μ hμ u hu hs
    obtain ⟨R, hR, huR⟩ := (hinv μ hμ).2.2 u hu hs
    exact ⟨R, Finset.mem_biUnion.2 ⟨μ, hμ, hR⟩, huR⟩

lemma reach_root {F : SimpleGraph (Fin n)} {μ : Molecule n} (hμ : μ.IsOf F) {v : Fin n}
    (hv : v ∈ μ.verts F) : F.Reachable v μ.root := by
  cases μ with
  | normal x y =>
    simp [Molecule.verts] at hv
    exact (hv.mono (SimpleGraph.deleteEdges_le _)).symm.trans (SimpleGraph.Adj.reachable hμ)
  | special r =>
    simp [Molecule.verts] at hv
    exact hv.symm

lemma mol_unique {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {μ ν : Molecule n} (hμ : μ ∈ M) (hν : ν ∈ M) {v : Fin n} (h : v ∈ μ.verts F)
    (h' : v ∈ ν.verts F) : μ = ν := by
  by_contra hne
  exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne) h h'

lemma mem_mol_of_path {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {μ : Molecule n} (hμ : μ ∈ M) {v c : Fin n} (hv : v ∈ μ.verts F)
    (hc : c ∈ pathVerts F v μ.root) (hcov : Covered F M c) : c ∈ μ.verts F := by
  classical
  have hof := hM.1 μ hμ
  cases hμc : μ with
  | special r =>
    subst hμc
    have hr : r ∈ (Molecule.special r).verts F := by simp [Molecule.verts]
    exact pathVerts_sub_conn hF (conn_verts F _) hv hr hc
  | normal x y =>
    subst hμc
    set S := (Molecule.normal x y).verts F with hS
    have hx : x ∈ S := by simp [hS, Molecule.verts]
    have hxy : F.Adj x y := hof
    have hconn : Conn F (insert y S) := by
      refine conn_of_center x (fun u hu => ?_)
      rcases Finset.mem_insert.1 hu with rfl | hu
      · refine ⟨SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil, fun a ha => ?_⟩
        simp at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hx
      · obtain ⟨p, hp⟩ := conn_verts F (Molecule.normal x y) u hu x hx
        exact ⟨p, fun a ha => Finset.mem_insert_of_mem (hp a ha)⟩
    have := pathVerts_sub_conn hF hconn (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self _ _) hc
    rcases Finset.mem_insert.1 this with h | h
    · obtain ⟨ν, hν, hcν⟩ := hcov
      subst h
      exact (hM.2.2 _ _ hμ ν hν hcν).elim
    · exact h

lemma below_trans {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {v c z : Fin n} (h1 : Below F M v c) (h2 : Below F M c z) :
    Below F M v z := by
  classical
  obtain ⟨μ, hμ, hv, hvc, hc⟩ := h1
  obtain ⟨ν, hν, hcν, hcz, hz⟩ := h2
  have hcμ := mem_mol_of_path hF hM hμ hv hc ⟨ν, hν, hcν⟩
  obtain rfl := mol_unique hM hμ hν hcμ hcν
  obtain ⟨p, hp, hcp⟩ := mem_pathVerts.1 hc
  have hzd : z ∈ (p.dropUntil c hcp).support := by
    obtain ⟨q, hq, hzq⟩ := mem_pathVerts.1 hz
    exact path_sub_walk hF hq z hzq
  refine ⟨μ, hμ, hv, ?_, mem_pathVerts.2 ⟨p, hp, p.support_dropUntil_subset hcp hzd⟩⟩
  rintro rfl
  have hnd := hp.support_nodup
  rw [← p.take_spec hcp, SimpleGraph.Walk.support_append] at hnd
  have hdis := (List.nodup_append.1 hnd).2.2
  rw [SimpleGraph.Walk.support_eq_cons (p.dropUntil c hcp)] at hzd
  rcases List.mem_cons.1 hzd with h | h
  · exact hvc h
  · exact hdis v (SimpleGraph.Walk.start_mem_support _) v h rfl

lemma below_region {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q)
    {R : Finset (Fin n)} (hR : R ∈ Q) {c z w : Fin n} (hc : c ∈ R) (hw : w ∈ R) (hz : z ∉ R)
    (h : Below F M c z) : Below F M w z := by
  classical
  obtain ⟨ν, hν, hRν⟩ := hQ.mol R hR
  obtain ⟨μ, hμ, hcμ, _, hzc⟩ := h
  obtain rfl := mol_unique hM hμ hν hcμ (hRν hc)
  obtain ⟨q⟩ := reach_root (hM.1 μ hμ) (hRν hw)
  have hq : (q.toPath : F.Walk w μ.root).IsPath := q.toPath.2
  obtain ⟨p, hp⟩ := hQ.conn R hR c hc w hw
  obtain ⟨r, hr, hzr⟩ := mem_pathVerts.1 hzc
  have := path_sub_walk hF (q := p.append q.toPath) hr z hzr
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 this with h | h
  · exact (hz (hp z h)).elim
  · refine ⟨μ, hμ, hRν hw, ?_, mem_pathVerts.2 ⟨_, hq, h⟩⟩
    rintro rfl
    exact hz hw

lemma inL_not_rcovered {F : SimpleGraph (Fin n)} {k : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q) {z : Fin n}
    (h : InL F M Q z) : ¬ RCovered Q z := by
  rcases h with h | ⟨x, hx⟩
  · exact h.2
  · rintro ⟨R, hR, hzR⟩
    obtain ⟨μ, hμ, hRμ⟩ := hQ.mol R hR
    exact hM.2.2 x z hx μ hμ (hRμ hzR)

lemma trans_cons (a b : EncVtx n) (l : List (EncVtx n)) :
    transitions (a :: b :: l) =
      (match a with
        | .minusRegion R => [(R, b)]
        | _ => []) ++ transitions (b :: l) := by
  cases a <;> simp [transitions]

section
variable (G F : SimpleGraph (Fin n)) (k θ : ℕ) (M : Finset (Molecule n))
  (Q : Finset (Finset (Fin n)))

abbrev Arc (a b : EncVtx n) : Prop := 0 < encCap G F k θ M Q a b

def Good (T : List (Finset (Fin n) × EncVtx n)) : Prop :=
  (∀ i R b R' b', T[i]? = some (R, b) → T[i+1]? = some (R', b') →
      ∃ z, b = EncVtx.minusNode z ∧ InL F M Q z ∧ ∀ w ∈ R', Below F M w z) ∧
  (∀ R b, T.getLast? = some (R, b) →
      (∃ z, b = EncVtx.plusNode z ∧ Slack k F z) ∨ ∃ L ∈ Q, b = EncVtx.plusRegion L) ∧
  (∀ x ∈ T, x.1 ∈ Q)

end

lemma descend {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k θ : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q) :
    ∀ (q : List (EncVtx n)) (z : Fin n), (EncVtx.minusNode z :: q).IsChain (Arc G F k θ M Q) →
      (EncVtx.minusNode z :: q).getLast? = some EncVtx.t →
      InL F M Q z ∧ ∃ R' q', (EncVtx.minusRegion R' :: q').length ≤ q.length ∧
        transitions (EncVtx.minusNode z :: q) = transitions (EncVtx.minusRegion R' :: q') ∧
        (EncVtx.minusRegion R' :: q').IsChain (Arc G F k θ M Q) ∧
        (EncVtx.minusRegion R' :: q').getLast? = some EncVtx.t ∧ R' ∈ Q ∧
        ∀ w ∈ R', Below F M w z := by
  intro q
  induction q with
  | nil => intro z _ h; simp at h
  | cons a q ih =>
    intro z hc hl
    rw [List.isChain_cons_cons] at hc
    obtain ⟨harc, hc⟩ := hc
    rw [List.getLast?_cons_cons] at hl
    have ht : transitions (EncVtx.minusNode z :: a :: q) = transitions (a :: q) := by
      rw [trans_cons]; rfl
    cases a with
    | s => simp [Arc, encCap] at harc
    | t => simp [Arc, encCap] at harc
    | plusNode u => simp [Arc, encCap] at harc
    | plusRegion u => simp [Arc, encCap] at harc
    | minusNode c =>
      simp only [Arc, encCap] at harc
      split_ifs at harc with h
      · obtain ⟨hz, _, hch⟩ := h
        obtain ⟨hcL, R', q', hlen, htr, h1, h2, h3, h4⟩ := ih c hc hl
        refine ⟨hz, R', q', ?_, ht.trans htr, h1, h2, h3, fun w hw => ?_⟩
        · rw [List.length_cons (a := EncVtx.minusNode c)]; omega
        · exact below_trans hF hM (h4 w hw) hch.2
      · omega
    | minusRegion R =>
      simp only [Arc, encCap] at harc
      split_ifs at harc with h
      · obtain ⟨hz, hR, c, hcR, hch⟩ := h
        refine ⟨hz, R, q, le_rfl, ht, hc, hl, hR, fun w hw => ?_⟩
        refine below_region (G := G) hF hM hQ hR hcR hw (fun hzR => ?_) hch.2
        exact inL_not_rcovered hM hQ hz ⟨R, hR, hzR⟩
      · omega

lemma after_plus {G F : SimpleGraph (Fin n)} {k θ : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (b : EncVtx n) (q : List (EncVtx n))
    (hb : (∃ z, b = EncVtx.plusNode z) ∨ ∃ L, b = EncVtx.plusRegion L)
    (hc : (b :: q).IsChain (Arc G F k θ M Q)) (hl : (b :: q).getLast? = some EncVtx.t) :
    transitions (b :: q) = [] := by
  cases q with
  | nil => simp [transitions]
  | cons a q =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨harc, hc⟩ := hc
    have ha : a = EncVtx.t := by
      rcases hb with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> cases a <;> simp [Arc, encCap] at harc ⊢
    subst ha
    cases q with
    | nil => rcases hb with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp [transitions]
    | cons a q =>
      rw [List.isChain_cons_cons] at hc
      simp [Arc, encCap] at hc

lemma good_of {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k θ : ℕ} {M : Finset (Molecule n)}
    (hM : IsMolDecomp F M) {Q : Finset (Finset (Fin n))} (hQ : RegFacts F k M Q) :
    ∀ (m : ℕ) (q : List (EncVtx n)) (R : Finset (Fin n)), q.length = m → R ∈ Q →
      (EncVtx.minusRegion R :: q).IsChain (Arc G F k θ M Q) →
      (EncVtx.minusRegion R :: q).getLast? = some EncVtx.t →
      ∃ b tl, transitions (EncVtx.minusRegion R :: q) = (R, b) :: tl ∧
        Good F k M Q ((R, b) :: tl) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q R hm hR hc hl
    cases q with
    | nil => simp at hl
    | cons a q =>
      rw [List.isChain_cons_cons] at hc
      obtain ⟨harc, hc⟩ := hc
      rw [List.getLast?_cons_cons] at hl
      have ht : transitions (EncVtx.minusRegion R :: a :: q) = (R, a) :: transitions (a :: q) := by
        rw [trans_cons]; rfl
      have plus : (∃ z, a = EncVtx.plusNode z ∧ Slack k F z) ∨
          (∃ L ∈ Q, a = EncVtx.plusRegion L) →
          ∃ b tl, transitions (EncVtx.minusRegion R :: a :: q) = (R, b) :: tl ∧
            Good F k M Q ((R, b) :: tl) := by
        intro h
        have h0 : transitions (a :: q) = [] := by
          refine after_plus a q ?_ hc hl
          rcases h with ⟨z, hz, _⟩ | ⟨L, _, hL⟩
          exacts [Or.inl ⟨z, hz⟩, Or.inr ⟨L, hL⟩]
        refine ⟨a, [], by rw [ht, h0], ?_, ?_, ?_⟩
        · intro i R1 b1 R2 b2 _ h2
          simp at h2
        · intro R1 b1 h1
          simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2]; exact h
        · intro x hx
          rw [List.mem_singleton] at hx
          rw [hx]; exact hR
      cases a with
      | s => simp [Arc, encCap] at harc
      | t => simp [Arc, encCap] at harc
      | minusRegion u => simp [Arc, encCap] at harc
      | plusNode z =>
        simp only [Arc, encCap] at harc
        split_ifs at harc with h
        · obtain ⟨_, _, _, _, _, hs⟩ := h
          exact plus (Or.inl ⟨z, rfl, hs⟩)
        · omega
      | plusRegion L =>
        simp only [Arc, encCap] at harc
        split_ifs at harc with h
        · exact plus (Or.inr ⟨L, h.2.1, rfl⟩)
        · omega
      | minusNode z =>
        obtain ⟨hz, R', q', hlen, htr, h1, h2, h3, h4⟩ := descend hF hM hQ q z hc hl
        have hlt : q'.length < m := by
          simp only [List.length_cons] at hlen hm
          omega
        obtain ⟨b', tl, htl, g1, g2, g3⟩ := ih q'.length hlt q' R' rfl h3 h1 h2
        refine ⟨_, (R', b') :: tl, by rw [ht, htr, htl], ?_, ?_, ?_⟩
        · intro i R1 b1 R2 b2 e1 e2
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
              zero_add, List.getElem?_cons_succ] at e1 e2
            refine ⟨z, e1.2.symm, hz, ?_⟩
            rw [← e2.1]; exact h4
          | succ i =>
            rw [List.getElem?_cons_succ] at e1 e2
            exact g1 i R1 b1 R2 b2 e1 e2
        · intro R1 b1 e
          rw [List.getLast?_cons_cons] at e
          exact g2 R1 b1 e
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [hR, g3 x hx]

end MinDegST.AddOne.Dev.L165

namespace MinDegST.AddOne

open Dev.L165 in
theorem chk_lemma_16_5 (n : ℕ) (G : SimpleGraph (Fin n)) (k θ : ℕ) (F : SimpleGraph (Fin n))
    (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n)))
    (hG : G.Connected) (hk : HasSpanningTreeLE G k) (hF : IsForestOf G F) (hfeas : Feasible k F)
    (hM : IsMolDecomp F M) (h𝓡 : IsRegionsOf G F k M 𝓡)
    (p : List (EncVtx n)) (hp : IsSimpleSTPath G F k θ M 𝓡 p) :
    (∃ A : Chain n, ReadOff G F k p A) ∧
      ∀ A : Chain n, ReadOff G F k p A → IsAugmentingChain G F k M 𝓡 A := by
  classical
  have hQ : RegFacts F k M 𝓡 := regFacts hF.2 hM h𝓡
  obtain ⟨hhead, hlast, _, hchain⟩ := hp
  have hne : Nonempty (Fin n) := hG.nonempty
  -- existence
  have hex : ∀ x ∈ transitions p, ∃ wz : Fin n × Fin n, wz.1 ∈ x.1 ∧ wz.2 ∉ x.1 ∧ G.Adj wz.1 wz.2 ∧
      (x.2 = EncVtx.minusNode wz.2 ∨ x.2 = EncVtx.plusNode wz.2 ∨
        ∃ L, x.2 = EncVtx.plusRegion L ∧ wz.2 ∈ L ∧ Saturated k F wz.2) := by
    intro x hx
    unfold transitions at hx
    rw [List.mem_filterMap] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    have harc : 0 < encCap G F k θ M 𝓡 a b := by
      have : ∀ l : List (EncVtx n), l.IsChain (fun a b => 0 < encCap G F k θ M 𝓡 a b) →
          (a, b) ∈ l.zip l.tail → 0 < encCap G F k θ M 𝓡 a b := by
        intro l
        induction l with
        | nil => simp
        | cons c l ih =>
          cases l with
          | nil => simp
          | cons d l =>
            intro hc hm
            rw [List.isChain_cons_cons] at hc
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩ | hm
            · exact hc.1
            · exact ih hc.2 hm
      exact this p hchain hab
    cases a with
    | minusRegion R =>
      simp only [Option.some.injEq] at hx
      subst hx
      cases b with
      | s => simp [encCap] at harc
      | t => simp [encCap] at harc
      | minusRegion u => simp [encCap] at harc
      | minusNode z =>
        simp only [encCap] at harc
        split_ifs at harc with h
        · obtain ⟨_, _, w, hw, hz, ha⟩ := h
          exact ⟨(w, z), hw, hz, ha, Or.inl rfl⟩
        · omega
      | plusNode z =>
        simp only [encCap] at harc
        split_ifs at harc with h
        · obtain ⟨_, w, hw, hz, ha, _⟩ := h
          exact ⟨(w, z), hw, hz, ha, Or.inr (Or.inl rfl)⟩
        · omega
      | plusRegion L =>
        simp only [encCap] at harc
        split_ifs at harc with h
        · obtain ⟨_, _, w, hw, z, hzL, hz, ha, hs⟩ := h
          exact ⟨(w, z), hw, hz, ha, Or.inr (Or.inr ⟨L, rfl, hzL, hs⟩)⟩
        · omega
    | s => simp at hx
    | t => simp at hx
    | minusNode u => simp at hx
    | plusNode u => simp at hx
    | plusRegion u => simp at hx
  refine ⟨?_, ?_⟩
  · have hex' : ∀ x : Finset (Fin n) × EncVtx n, ∃ wz : Fin n × Fin n, x ∈ transitions p →
        wz.1 ∈ x.1 ∧ wz.2 ∉ x.1 ∧ G.Adj wz.1 wz.2 ∧
        (x.2 = EncVtx.minusNode wz.2 ∨ x.2 = EncVtx.plusNode wz.2 ∨
          ∃ L, x.2 = EncVtx.plusRegion L ∧ wz.2 ∈ L ∧ Saturated k F wz.2) := by
      intro x
      by_cases h : x ∈ transitions p
      · obtain ⟨wz, hwz⟩ := hex x h
        exact ⟨wz, fun _ => hwz⟩
      · exact ⟨(Classical.arbitrary _, Classical.arbitrary _), fun h' => (h h').elim⟩
    choose g hg using hex'
    refine ⟨⟨(transitions p).map (fun x => (g x).1), (transitions p).map (fun x => (g x).2)⟩,
      by simp, by simp, ?_⟩
    intro i R b w z h1 h2 h3
    simp only [List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2 h3
    have := hg (R, b) (List.mem_of_getElem? h1)
    rw [h2, h3] at this
    exact this
  · intro A hA
    obtain ⟨hws, hzs, hR⟩ := hA
    -- structure of p
    have hstruct : ∃ R0 b tl, transitions p = (R0, b) :: tl ∧ Good F k M 𝓡 ((R0, b) :: tl) ∧
        ∃ r, Molecule.special r ∈ M ∧ r ∈ R0 := by
      match p, hhead, hlast, hchain with
      | [], h, _, _ => simp at h
      | [a], h, h', _ =>
        simp at h h'
        rw [h] at h'
        cases h'
      | a :: v :: rest, h, hl, hc =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        rw [List.isChain_cons_cons] at hc
        obtain ⟨harc, hc⟩ := hc
        rw [List.getLast?_cons_cons] at hl
        cases v with
        | s => simp [encCap] at harc
        | t => simp [encCap] at harc
        | minusNode u => simp [encCap] at harc
        | plusNode u => simp [encCap] at harc
        | plusRegion u => simp [encCap] at harc
        | minusRegion R0 =>
          simp only [encCap] at harc
          split_ifs at harc with h
          · obtain ⟨b, tl, h1, h2⟩ := good_of hF.2 hM hQ _ rest R0 rfl h.1 hc hl
            refine ⟨R0, b, tl, ?_, h2, h.2⟩
            rw [trans_cons]; exact h1
          · omega
    obtain ⟨R0, b0, tl, htr, ⟨g1, g2, g3⟩, hsp⟩ := hstruct
    rw [← htr] at g1 g2 g3
    have hlen : 1 ≤ (transitions p).length := by rw [htr]; simp
    have get : ∀ i, i < (transitions p).length → ∃ R b w z, (transitions p)[i]? = some (R, b) ∧
        A.ws[i]? = some w ∧ A.zs[i]? = some z := by
      intro i hi
      exact ⟨_, _, _, _, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro w0 hw0
      obtain ⟨R, b, w, z, e1, e2, e3⟩ := get 0 (by omega)
      have := hR 0 R b w z e1 e2 e3
      rw [hw0, Option.some.injEq] at e2
      rw [htr] at e1
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at e1
      subst e2
      rw [← e1.1] at this
      refine ⟨R0, g3 (R0, b0) (by rw [htr]; simp), this.1, hsp⟩
    · intro i w z w' hw hz hw'
      have hi : i + 1 < (transitions p).length := by
        rw [← hws]
        exact (List.getElem?_eq_some_iff.1 hw').1
      obtain ⟨R, b, w1, z1, e1, e2, e3⟩ := get i (by omega)
      obtain ⟨R', b', w2, z2, f1, f2, f3⟩ := get (i+1) hi
      have h1 := hR i R b w1 z1 e1 e2 e3
      have h2 := hR (i+1) R' b' w2 z2 f1 f2 f3
      rw [hw, Option.some.injEq] at e2
      rw [hz, Option.some.injEq] at e3
      rw [hw', Option.some.injEq] at f2
      subst e2 e3 f2
      obtain ⟨z0, hb, hL, hbel⟩ := g1 i R b R' b' e1 f1
      have : z0 = z := by
        rcases h1.2.2.2 with h | h | ⟨L, h, _⟩
        · rw [hb] at h; exact EncVtx.minusNode.inj h
        · rw [hb] at h; cases h
        · rw [hb] at h; cases h
      subst this
      refine ⟨h1.2.2.1, ?_, R', g3 (R', b') (List.mem_of_getElem? f1), h2.1, hbel _ h2.1⟩
      exact hL.symm
    · intro w z hw hz
      rw [List.getLast?_eq_getElem?] at hw hz
      rw [hws] at hw
      rw [hzs] at hz
      obtain ⟨R, b, w1, z1, e1, e2, e3⟩ := get ((transitions p).length - 1) (by omega)
      have h1 := hR _ R b w1 z1 e1 e2 e3
      rw [hw, Option.some.injEq] at e2
      rw [hz, Option.some.injEq] at e3
      subst e2 e3
      have hRQ : R ∈ 𝓡 := g3 (R, b) (List.mem_of_getElem? e1)
      refine ⟨h1.2.2.1, ?_, ?_⟩
      · intro R' hR' hwR'
        rw [hQ.disj R' hR' R hRQ w hwR' h1.1]
        exact h1.2.1
      · rcases g2 R b (by rw [List.getLast?_eq_getElem?]; exact e1) with ⟨z0, hb, hs⟩ | ⟨L, hL, hb⟩
        · right
          rcases h1.2.2.2 with h | h | ⟨L, h, _⟩
          · rw [hb] at h; cases h
          · rw [hb] at h; rw [← EncVtx.plusNode.inj h]; exact hs
          · rw [hb] at h; cases h
        · left
          rcases h1.2.2.2 with h | h | ⟨L', h, hzL, _⟩
          · rw [hb] at h; cases h
          · rw [hb] at h; cases h
          · rw [hb] at h
            rw [← EncVtx.plusRegion.inj h] at hzL
            exact ⟨L, hL, hzL⟩

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_16_5 := @MinDegST.AddOne.chk_lemma_16_5
