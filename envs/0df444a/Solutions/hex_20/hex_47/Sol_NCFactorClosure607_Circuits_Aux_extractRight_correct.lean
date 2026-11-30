-- Prove2me | solution 1 for NCFactorClosure607.Circuits.Aux.extractRight_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:08:01.393992+00:00
-- url     : https://prove2.me/submissions/04ae174f-ed0e-4aac-91be-ff438ee198f1

import Mathlib
import Definitions.hex_77.hex_b2.Def_NCFactorClosure607_Circuits_Extraction

universe u v

open NCFactorClosure607.Circuits

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NCFactorClosure607.Circuits.ER

open Extraction

section
variable {F : Type*} [Field F] {X : Type*}

def runF {α : Type*} (f : List α → Gate F X → α) (L : List (Gate F X)) : List α :=
  L.foldl (fun acc g => acc ++ [f acc g]) []

theorem runF_snoc {α : Type*} (f : List α → Gate F X → α) (L : List (Gate F X))
    (g : Gate F X) : runF f (L ++ [g]) = runF f L ++ [f (runF f L) g] := by
  simp [runF, List.foldl_append]

theorem runF_length {α : Type*} (f : List α → Gate F X → α) (L : List (Gate F X)) :
    (runF f L).length = L.length := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L g ih => rw [runF_snoc]; simp [ih]

theorem runF_append {α : Type*} (f : List α → Gate F X → α) (L M : List (Gate F X)) :
    ∃ R, runF f (L ++ M) = runF f L ++ R := by
  induction M using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton M g ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R ++ [f (runF f (L ++ M)) g], ?_⟩
    rw [← List.append_assoc, runF_snoc, hR, List.append_assoc]

theorem runF_getD_append {α : Type*} (f : List α → Gate F X → α) (L M : List (Gate F X))
    (i : ℕ) (hi : i < L.length) (dflt : α) :
    (runF f (L ++ M)).getD i dflt = (runF f L).getD i dflt := by
  obtain ⟨R, hR⟩ := runF_append f L M
  rw [hR, List.getD_append _ _ _ _ (by rw [runF_length]; exact hi)]

theorem runF_getD_last {α : Type*} (f : List α → Gate F X → α) (L : List (Gate F X))
    (g : Gate F X) (dflt : α) :
    (runF f (L ++ [g])).getD L.length dflt = f (runF f L) g := by
  rw [runF_snoc, List.getD_append_right _ _ _ _ (by rw [runF_length])]
  simp [runF_length]

theorem runF_getLastD {α : Type*} (f : List α → Gate F X → α) (L : List (Gate F X))
    (g : Gate F X) (dflt : α) :
    (runF f (L ++ [g])).getLastD dflt = f (runF f L) g := by
  rw [runF_snoc, List.getLastD_concat]

theorem getLastD_eq_getD {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

noncomputable def vv (L : List (Gate F X)) (i : ℕ) : FreeAlgebra F X :=
  (runF Gate.value L).getD i 0

def dd (L : List (Gate F X)) (i : ℕ) : ℕ := (runF Gate.synDegree L).getD i 0

theorem vv_append (L M : List (Gate F X)) (i : ℕ) (hi : i < L.length) :
    vv (L ++ M) i = vv L i := runF_getD_append _ L M i hi 0

theorem dd_append (L M : List (Gate F X)) (i : ℕ) (hi : i < L.length) :
    dd (L ++ M) i = dd L i := runF_getD_append _ L M i hi 0

theorem vv_last (L : List (Gate F X)) (g : Gate F X) :
    vv (L ++ [g]) L.length = g.value (runF Gate.value L) := runF_getD_last _ L g 0

theorem dd_last (L : List (Gate F X)) (g : Gate F X) :
    dd (L ++ [g]) L.length = g.synDegree (runF Gate.synDegree L) := runF_getD_last _ L g 0

def WFL (L : List (Gate F X)) : Prop :=
  ∀ (k : ℕ) (g : Gate F X), L[k]? = some g → g.OperandsBelow k

theorem WFL_nil : WFL ([] : List (Gate F X)) := by
  intro k g h; simp at h

theorem WFL_snoc (L : List (Gate F X)) (g : Gate F X) (hL : WFL L)
    (hg : g.OperandsBelow L.length) : WFL (L ++ [g]) := by
  intro k g' h
  rcases lt_trichotomy k L.length with hk | hk | hk
  · rw [List.getElem?_append_left hk] at h; exact hL k g' h
  · subst hk; rw [List.getElem?_append_right (le_refl _)] at h; simp at h; subst h; exact hg
  · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h

theorem WFL_head (L rest : List (Gate F X)) (g : Gate F X) (h : WFL (L ++ g :: rest)) :
    g.OperandsBelow L.length := by
  apply h L.length g
  rw [List.getElem?_append_right (le_refl _)]; simp

def PosOK (acc : List (Gate F X)) (pos : ℕ) (t : FreeAlgebra F X) (B : ℕ) : Prop :=
  pos < acc.length ∧ vv acc pos = t ∧ dd acc pos ≤ B

theorem PosOK.mono {acc : List (Gate F X)} {pos : ℕ} {t : FreeAlgebra F X} {B : ℕ}
    (h : PosOK acc pos t B) (M : List (Gate F X)) : PosOK (acc ++ M) pos t B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [vv_append _ _ _ h1, h2]
  · rw [dd_append _ _ _ h1]; exact h3

theorem push_eq (acc : List (Gate F X)) (g : Gate F X) : push acc g = (acc ++ [g], acc.length) :=
  rfl


def sopStep (st : List (Gate F X) × ℕ) (pr : ℕ × ℕ) : List (Gate F X) × ℕ :=
  let st₁ := push st.1 (.mul pr.1 pr.2)
  push st₁.1 (.add st.2 st₁.2)

theorem sop_cons (acc : List (Gate F X)) (i j : ℕ) (rest : List (ℕ × ℕ)) :
    sumOfProducts acc ((i, j) :: rest) = rest.foldl sopStep (push acc (.mul i j)) := rfl

theorem sop_fold (acc : List (Gate F X)) (B : ℕ) (rest : List (ℕ × ℕ))
    (hp : ∀ pr ∈ rest, pr.1 < acc.length ∧ pr.2 < acc.length ∧ dd acc pr.1 + dd acc pr.2 ≤ B) :
    ∀ (st : List (Gate F X) × ℕ) (M : List (Gate F X)) (S : FreeAlgebra F X),
      st.1 = acc ++ M → WFL st.1 → PosOK st.1 st.2 S B →
      ∃ M', (rest.foldl sopStep st).1 = acc ++ M' ∧ M'.length = M.length + 2 * rest.length ∧
        WFL (rest.foldl sopStep st).1 ∧
        PosOK (rest.foldl sopStep st).1 (rest.foldl sopStep st).2
          (S + (rest.map fun pr => vv acc pr.1 * vv acc pr.2).sum) B := by
  induction rest with
  | nil =>
    intro st M S h1 h2 h3
    exact ⟨M, h1, by simp, h2, by simpa using h3⟩
  | cons pr rest ih =>
    intro st M S h1 h2 h3
    obtain ⟨hp1, hp2, hp3⟩ := hp pr (by simp)
    have hlen : acc.length ≤ st.1.length := by rw [h1]; simp
    have hva : vv st.1 pr.1 = vv acc pr.1 := by rw [h1, vv_append _ _ _ hp1]
    have hvb : vv st.1 pr.2 = vv acc pr.2 := by rw [h1, vv_append _ _ _ hp2]
    have hda : dd st.1 pr.1 = dd acc pr.1 := by rw [h1, dd_append _ _ _ hp1]
    have hdb : dd st.1 pr.2 = dd acc pr.2 := by rw [h1, dd_append _ _ _ hp2]
    obtain ⟨q1, q2, q3⟩ := h3
    have hst : sopStep st pr =
        (st.1 ++ [Gate.mul pr.1 pr.2] ++ [Gate.add st.2 st.1.length],
          (st.1 ++ [Gate.mul pr.1 pr.2]).length) := rfl
    have key := ih (fun pr' h => hp pr' (by simp [h])) (sopStep st pr)
      (M ++ [Gate.mul pr.1 pr.2, Gate.add st.2 st.1.length])
      (S + vv acc pr.1 * vv acc pr.2) (by rw [hst, h1]; simp) ?_ ?_
    · obtain ⟨M', e1, e2, e3, e4⟩ := key
      refine ⟨M', e1, by rw [e2]; simp; ring, e3, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [← add_assoc]; exact e4
    · rw [hst]
      apply WFL_snoc
      · apply WFL_snoc _ _ h2
        exact ⟨by omega, by omega⟩
      · simp only [Gate.OperandsBelow, List.length_append, List.length_singleton]; omega
    · rw [hst]
      refine ⟨by simp, ?_, ?_⟩
      · rw [vv_last]
        show (runF Gate.value (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.2 0 +
            (runF Gate.value (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.1.length 0 = _
        have e1 : (runF Gate.value (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.2 0 = S := by
          rw [runF_getD_append _ _ _ _ q1]; exact q2
        have e2 : (runF Gate.value (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.1.length 0 =
            vv acc pr.1 * vv acc pr.2 := by
          have := vv_last st.1 (Gate.mul pr.1 pr.2)
          unfold vv at this; rw [this, ← hva, ← hvb]; rfl
        rw [e1, e2]
      · rw [dd_last]
        show max ((runF Gate.synDegree (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.2 0)
            ((runF Gate.synDegree (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.1.length 0) ≤ B
        have e1 : (runF Gate.synDegree (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.2 0 ≤ B := by
          rw [runF_getD_append _ _ _ _ q1]; exact q3
        have e2 : (runF Gate.synDegree (st.1 ++ [Gate.mul pr.1 pr.2])).getD st.1.length 0 ≤ B := by
          have := dd_last st.1 (Gate.mul pr.1 pr.2)
          unfold dd at this; rw [this]
          show dd st.1 pr.1 + dd st.1 pr.2 ≤ B
          rw [hda, hdb]; exact hp3
        omega

theorem sop_spec (acc : List (Gate F X)) (pairs : List (ℕ × ℕ)) (hne : pairs ≠ []) (B : ℕ)
    (hp : ∀ pr ∈ pairs, pr.1 < acc.length ∧ pr.2 < acc.length ∧ dd acc pr.1 + dd acc pr.2 ≤ B)
    (hw : WFL acc) :
    ∃ M, (sumOfProducts acc pairs).1 = acc ++ M ∧ M.length = 2 * pairs.length - 1 ∧
      WFL (sumOfProducts acc pairs).1 ∧
      PosOK (sumOfProducts acc pairs).1 (sumOfProducts acc pairs).2
        ((pairs.map fun pr => vv acc pr.1 * vv acc pr.2).sum) B := by
  obtain ⟨⟨i, j⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hp1, hp2, hp3⟩ := hp (i, j) (by simp)
  rw [sop_cons]
  obtain ⟨M', e1, e2, e3, e4⟩ := sop_fold acc B rest (fun pr h => hp pr (by simp [h]))
    (push acc (.mul i j)) [Gate.mul i j] (vv acc i * vv acc j) rfl
    (WFL_snoc _ _ hw ⟨hp1, hp2⟩)
    ⟨by simp [push_eq], by rw [push_eq]; exact vv_last _ _, by
      rw [push_eq]; show dd (acc ++ [Gate.mul i j]) acc.length ≤ B; rw [dd_last]; exact hp3⟩
  refine ⟨M', e1, by rw [e2]; simp; omega, e3, ?_⟩
  simpa using e4

def GSpec {b : ℕ} (acc0 : List (Gate F X)) (N : ℕ)
    (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ)
    (target : State b → State b → FreeAlgebra F X) (B : ℕ) : Prop :=
  ∀ (acc M : List (Gate F X)), acc = acc0 ++ M → WFL acc → ∀ p q,
    ∃ M', (gadget acc p q).1 = acc ++ M' ∧ M'.length ≤ N ∧ WFL (gadget acc p q).1 ∧
      PosOK (gadget acc p q).1 (gadget acc p q).2 (target p q) B

def blockStep {b : ℕ} (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ)
    (st : List (Gate F X) × (State b → State b → ℕ)) (pq : State b × State b) :
    List (Gate F X) × (State b → State b → ℕ) :=
  let r := gadget st.1 pq.1 pq.2
  (r.1, fun p q => if p = pq.1 ∧ q = pq.2 then r.2 else st.2 p q)

theorem block_eq {b : ℕ} (acc : List (Gate F X))
    (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ) :
    block acc gadget = (entryList b).foldl (blockStep gadget) (acc, fun _ _ => 0) := rfl

theorem block_fold {b : ℕ} (acc0 : List (Gate F X)) (N B : ℕ)
    (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ)
    (target : State b → State b → FreeAlgebra F X) (hg : GSpec acc0 N gadget target B)
    (l : List (State b × State b)) :
    ∀ (st : List (Gate F X) × (State b → State b → ℕ)) (D : List (State b × State b))
      (M : List (Gate F X)), st.1 = acc0 ++ M → M.length ≤ N * D.length → WFL st.1 →
      (∀ pq ∈ D, PosOK st.1 (st.2 pq.1 pq.2) (target pq.1 pq.2) B) →
      ∃ M', (l.foldl (blockStep gadget) st).1 = acc0 ++ M' ∧ M'.length ≤ N * (D ++ l).length ∧
        WFL (l.foldl (blockStep gadget) st).1 ∧
        ∀ pq ∈ D ++ l, PosOK (l.foldl (blockStep gadget) st).1
          ((l.foldl (blockStep gadget) st).2 pq.1 pq.2) (target pq.1 pq.2) B := by
  induction l with
  | nil => intro st D M h1 h2 h3 h4; exact ⟨M, h1, by simpa using h2, h3, by simpa using h4⟩
  | cons pq l ih =>
    intro st D M h1 h2 h3 h4
    obtain ⟨M1, g1, g2, g3, g4⟩ := hg st.1 M h1 h3 pq.1 pq.2
    have := ih (blockStep gadget st pq) (D ++ [pq]) (M ++ M1)
      (by show (gadget st.1 pq.1 pq.2).1 = _; rw [g1, h1, List.append_assoc])
      (by simp; rw [mul_add]; omega) g3 ?_
    · simpa using this
    · intro pq' hpq'
      show PosOK (gadget st.1 pq.1 pq.2).1
        (if pq'.1 = pq.1 ∧ pq'.2 = pq.2 then (gadget st.1 pq.1 pq.2).2 else st.2 pq'.1 pq'.2) _ _
      by_cases hc : pq'.1 = pq.1 ∧ pq'.2 = pq.2
      · rw [if_pos hc, hc.1, hc.2]; exact g4
      · rw [if_neg hc]
        have hmem : pq' ∈ D := by
          rcases List.mem_append.1 hpq' with h | h
          · exact h
          · simp at h; subst h; exact absurd ⟨rfl, rfl⟩ hc
        rw [g1]; exact (h4 pq' hmem).mono M1

theorem mem_entryList {b : ℕ} (p q : State b) : (p, q) ∈ entryList b := by
  have hs : ∀ r : State b, r ∈ states b := by
    intro r; rcases r with _ | i
    · simp [states]
    · simp [states]
  simp only [entryList, List.mem_flatMap, List.mem_map]
  exact ⟨p, hs p, q, hs q, rfl⟩

theorem length_entryList (b : ℕ) : (entryList b).length = (b + 2) ^ 2 := by
  simp [entryList, states, List.length_flatMap, Function.comp_def, List.map_const',
    List.sum_replicate]
  ring

theorem block_spec {b : ℕ} (acc0 : List (Gate F X)) (N B : ℕ)
    (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ)
    (target : State b → State b → FreeAlgebra F X) (hg : GSpec acc0 N gadget target B)
    (hw : WFL acc0) :
    ∃ M, (block acc0 gadget).1 = acc0 ++ M ∧ M.length ≤ N * (b + 2) ^ 2 ∧
      WFL (block acc0 gadget).1 ∧
      ∀ p q, PosOK (block acc0 gadget).1 ((block acc0 gadget).2 p q) (target p q) B := by
  rw [block_eq]
  obtain ⟨M, e1, e2, e3, e4⟩ := block_fold acc0 N B gadget target hg (entryList b)
    (acc0, fun _ _ => 0) [] [] (by simp) (by simp) hw (by simp)
  refine ⟨M, e1, by simpa [length_entryList] using e2, e3, fun p q => ?_⟩
  exact e4 (p, q) (by simpa using mem_entryList p q)

theorem sum_states {R : Type*} [AddCommMonoid R] (b : ℕ) (f : State b → R) :
    ((states b).map f).sum = ∑ r, f r := by
  simp [states, Fintype.sum_option, Fin.sum_univ_def, List.map_map, Function.comp_def]

theorem length_states (b : ℕ) : (states b).length = b + 2 := by simp [states]

noncomputable def gad (data : CofactorData F X) (tabs : List (State data.b → State data.b → ℕ)) :
    Gate F X → List (Gate F X) → State data.b → State data.b → List (Gate F X) × ℕ
  | .const a => fun acc p q => push acc (.const (if p = q then a else 0))
  | .var x => fun acc p q =>
      match p, q with
      | none, none => push acc (.var x)
      | none, some j => push acc (.const (data.eraseMatrix x 0 j))
      | some _, none => push acc (.const 0)
      | some i, some j => push acc (.const (data.eraseMatrix x i j))
  | .add i j => fun acc p q =>
      push acc (.add ((tabs.getD i fun _ _ => 0) p q) ((tabs.getD j fun _ _ => 0) p q))
  | .mul i j => fun acc p q =>
      sumOfProducts acc ((states data.b).map fun r =>
        ((tabs.getD i fun _ _ => 0) p r, (tabs.getD j fun _ _ => 0) r q))

theorem gateBlock_eq (data : CofactorData F X) (tabs : List (State data.b → State data.b → ℕ))
    (acc : List (Gate F X)) (g : Gate F X) :
    gateBlock data tabs acc g = block acc (gad data tabs g) := by
  cases g <;> rfl

def TabInv (data : CofactorData F X) (L : List (Gate F X))
    (tabs : List (State data.b → State data.b → ℕ)) (acc : List (Gate F X)) : Prop :=
  tabs.length = L.length ∧ ∀ i < L.length, ∀ p q,
    PosOK acc ((tabs.getD i fun _ _ => 0) p q) (data.substMatrix (vv L i) p q) (dd L i)

theorem push_spec (acc : List (Gate F X)) (g : Gate F X) (hw : WFL acc)
    (hg : g.OperandsBelow acc.length) (t : FreeAlgebra F X) (B N : ℕ) (hN : 1 ≤ N)
    (ht : g.value (runF Gate.value acc) = t) (hB : g.synDegree (runF Gate.synDegree acc) ≤ B) :
    ∃ M', (push acc g).1 = acc ++ M' ∧ M'.length ≤ N ∧ WFL (push acc g).1 ∧
      PosOK (push acc g).1 (push acc g).2 t B := by
  refine ⟨[g], rfl, by simpa using hN, WFL_snoc _ _ hw hg, by simp [push_eq], ?_, ?_⟩
  · rw [push_eq]; show vv (acc ++ [g]) acc.length = t; rw [vv_last]; exact ht
  · rw [push_eq]; show dd (acc ++ [g]) acc.length ≤ B; rw [dd_last]; exact hB

theorem gad_spec (data : CofactorData F X) (L : List (Gate F X))
    (tabs : List (State data.b → State data.b → ℕ)) (acc0 : List (Gate F X))
    (hT : TabInv data L tabs acc0) (g : Gate F X) (hg : g.OperandsBelow L.length) :
    GSpec acc0 (2 * data.b + 3) (gad data tabs g)
      (fun p q => data.substMatrix (vv (L ++ [g]) L.length) p q) (dd (L ++ [g]) L.length) := by
  intro acc M hacc hw p q
  have hlen : acc0.length ≤ acc.length := by rw [hacc]; simp
  have tabOK : ∀ i < L.length, ∀ p q,
      PosOK acc ((tabs.getD i fun _ _ => 0) p q) (data.substMatrix (vv L i) p q) (dd L i) := by
    intro i hi p q; rw [hacc]; exact (hT.2 i hi p q).mono M
  rw [vv_last, dd_last]
  cases g with
  | const a =>
    refine push_spec acc (Gate.const (if p = q then a else 0)) hw trivial _ _ _ (by omega) ?_ ?_
    · show algebraMap F (FreeAlgebra F X) (if p = q then a else 0) = _
      simp only [Gate.value, CofactorData.substMatrix, AlgHom.commutes,
        Matrix.algebraMap_matrix_apply]
      split_ifs <;> simp
    · simp [Gate.synDegree]
  | var x =>
    have hv : (Gate.var x : Gate F X).value (runF Gate.value L) = FreeAlgebra.ι F x := rfl
    rw [hv]
    simp only [CofactorData.substMatrix, FreeAlgebra.lift_ι_apply]
    rcases p with _ | i <;> rcases q with _ | j
    · refine push_spec acc (Gate.var x) hw trivial _ _ _ (by omega) ?_ ?_
      · rfl
      · simp [Gate.synDegree]
    · refine push_spec acc (Gate.const (data.eraseMatrix x 0 j)) hw trivial _ _ _ (by omega) ?_ ?_
      · rfl
      · simp [Gate.synDegree]
    · refine push_spec acc (Gate.const 0) hw trivial _ _ _ (by omega) ?_ ?_
      · show algebraMap F (FreeAlgebra F X) 0 = _; simp [CofactorData.transMatrix]
      · simp [Gate.synDegree]
    · refine push_spec acc (Gate.const (data.eraseMatrix x i j)) hw trivial _ _ _ (by omega) ?_ ?_
      · rfl
      · simp [Gate.synDegree]
  | add i j =>
    obtain ⟨hi, hj⟩ := hg
    obtain ⟨a1, a2, a3⟩ := tabOK i hi p q
    obtain ⟨b1, b2, b3⟩ := tabOK j hj p q
    refine push_spec acc (Gate.add ((tabs.getD i fun _ _ => 0) p q) ((tabs.getD j fun _ _ => 0) p q))
      hw ⟨a1, b1⟩ _ _ _ (by omega) ?_ ?_
    · show vv acc _ + vv acc _ = _
      rw [a2, b2]
      show _ = data.substMatrix (vv L i + vv L j) p q
      simp only [CofactorData.substMatrix, map_add, Matrix.add_apply]
    · show max (dd acc _) (dd acc _) ≤ max (dd L i) (dd L j)
      exact max_le_max a3 b3
  | mul i j =>
    obtain ⟨hi, hj⟩ := hg
    have hgad : gad data tabs (Gate.mul i j) acc p q = sumOfProducts acc ((states data.b).map fun r =>
        ((tabs.getD i fun _ _ => 0) p r, (tabs.getD j fun _ _ => 0) r q)) := rfl
    rw [hgad]
    obtain ⟨M', e1, e2, e3, e4⟩ := sop_spec acc ((states data.b).map fun r =>
        ((tabs.getD i fun _ _ => 0) p r, (tabs.getD j fun _ _ => 0) r q))
      (by simp [states]) (dd L i + dd L j) (by
        intro pr hpr
        simp only [List.mem_map] at hpr
        obtain ⟨r, _, rfl⟩ := hpr
        obtain ⟨a1, a2, a3⟩ := tabOK i hi p r
        obtain ⟨b1, b2, b3⟩ := tabOK j hj r q
        exact ⟨a1, b1, by dsimp only; omega⟩) hw
    · refine ⟨M', e1, by rw [e2]; simp [length_states]; omega, e3, ?_⟩
      show PosOK _ _ (data.substMatrix (vv L i * vv L j) p q) (dd L i + dd L j)
      have hval : ((List.map (fun r => ((tabs.getD i fun _ _ => 0) p r,
          (tabs.getD j fun _ _ => 0) r q)) (states data.b)).map
            fun pr => vv acc pr.1 * vv acc pr.2).sum = data.substMatrix (vv L i * vv L j) p q := by
        rw [List.map_map, sum_states]
        simp only [CofactorData.substMatrix, map_mul, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro r _
        simp only [Function.comp_apply]
        rw [(tabOK i hi p r).2.1, (tabOK j hj r q).2.1]
        rfl
      rw [hval] at e4; exact e4

noncomputable def substStep (data : CofactorData F X)
    (st : List (Gate F X) × List (State data.b → State data.b → ℕ)) (g : Gate F X) :
    List (Gate F X) × List (State data.b → State data.b → ℕ) :=
  let r := gateBlock data st.2 st.1 g
  (r.1, st.2 ++ [r.2])

theorem substGates_eq (data : CofactorData F X) (C : Circuit F X) :
    substGates data C = C.gates.foldl (substStep data) ([], []) := rfl

def SInv (data : CofactorData F X) (L : List (Gate F X))
    (st : List (Gate F X) × List (State data.b → State data.b → ℕ)) : Prop :=
  TabInv data L st.2 st.1 ∧ WFL st.1 ∧
    st.1.length ≤ L.length * ((2 * data.b + 3) * (data.b + 2) ^ 2)

theorem subst_step (data : CofactorData F X) (L : List (Gate F X)) (g : Gate F X)
    (st : List (Gate F X) × List (State data.b → State data.b → ℕ))
    (hI : SInv data L st) (hg : g.OperandsBelow L.length) :
    SInv data (L ++ [g]) (substStep data st g) := by
  obtain ⟨hT, hw, hs⟩ := hI
  obtain ⟨M, e1, e2, e3, e4⟩ := block_spec st.1 _ _ (gad data st.2 g) _
    (gad_spec data L st.2 st.1 hT g hg) hw
  have hsb : substStep data st g = ((block st.1 (gad data st.2 g)).1,
      st.2 ++ [(block st.1 (gad data st.2 g)).2]) := by
    simp only [substStep, gateBlock_eq]
  rw [hsb]
  refine ⟨⟨by simp [hT.1], ?_⟩, e3, ?_⟩
  · intro i hi p q
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [List.getD_append _ _ _ _ (by rw [hT.1]; exact hi), vv_append _ _ _ hi,
        dd_append _ _ _ hi, e1]
      exact (hT.2 i hi p q).mono M
    · subst hi
      rw [List.getD_append_right _ _ _ _ (by rw [hT.1]), hT.1]
      simpa using e4 p q
  · rw [e1]; simp only [List.length_append, List.length_singleton]
    rw [add_mul, one_mul]; omega

theorem subst_fold (data : CofactorData F X) (rest : List (Gate F X)) :
    ∀ (L : List (Gate F X)) (st : List (Gate F X) × List (State data.b → State data.b → ℕ)),
      WFL (L ++ rest) → SInv data L st → SInv data (L ++ rest) (rest.foldl (substStep data) st) := by
  induction rest with
  | nil => intro L st _ h; simpa using h
  | cons g rest ih =>
    intro L st hw h
    have h1 := subst_step data L g st h (WFL_head L rest g hw)
    have := ih (L ++ [g]) (substStep data st g) (by simpa using hw) h1
    simpa using this

theorem substGates_spec (data : CofactorData F X) (C : Circuit F X) (hC : WFL C.gates) :
    SInv data C.gates (substGates data C) := by
  rw [substGates_eq]
  have := subst_fold data C.gates [] ([], []) (by simpa using hC)
    ⟨⟨rfl, fun i hi => by simp at hi⟩, WFL_nil, by simp⟩
  simpa using this

theorem eval_mk (L : List (Gate F X)) : (⟨L⟩ : Circuit F X).eval = (runF Gate.value L).getLastD 0 :=
  rfl

theorem synDeg_mk (L : List (Gate F X)) :
    (⟨L⟩ : Circuit F X).synDeg = (runF Gate.synDegree L).getLastD 0 := rfl

theorem eval_eq_vv (C : Circuit F X) : C.eval = vv C.gates (C.gates.length - 1) := by
  show (runF Gate.value C.gates).getLastD 0 = _
  rw [getLastD_eq_getD , runF_length]; rfl

theorem synDeg_eq_dd (C : Circuit F X) : C.synDeg = dd C.gates (C.gates.length - 1) := by
  show (runF Gate.synDegree C.gates).getLastD 0 = _
  rw [getLastD_eq_getD , runF_length]; rfl

theorem arith (s b : ℕ) (hs : 1 ≤ s) (hb : 1 ≤ b) :
    s * ((2 * b + 3) * (b + 2) ^ 2) + 2 ≤ 47 * s * b ^ 3 := by
  have h1 : (2 * b + 3) * (b + 2) ^ 2 ≤ 45 * b ^ 3 := by
    have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
    have hb3 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right hb (by norm_num)
    have hb4 : b ≤ b ^ 2 := by nlinarith
    nlinarith
  have h2 : 1 ≤ s * b ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : s * ((2 * b + 3) * (b + 2) ^ 2) ≤ s * (45 * b ^ 3) := Nat.mul_le_mul_left _ h1
  nlinarith

theorem main_pos (C : Circuit F X) (data : CofactorData F X) (hC : C.WellFormed)
    (hb : 1 ≤ data.b) :
    (extractRight C data).WellFormed ∧
    (extractRight C data).eval =
      algebraMap F (FreeAlgebra F X) data.c⁻¹ *
        data.substMatrix C.eval none (some (Fin.last data.b)) ∧
    (extractRight C data).size ≤ 47 * C.size * data.b ^ 3 ∧
    (extractRight C data).synDeg ≤ C.synDeg := by
  obtain ⟨hne, hw⟩ := hC
  have hs : 1 ≤ C.gates.length := List.length_pos_of_ne_nil hne
  obtain ⟨⟨hT1, hT2⟩, hW, hS⟩ := substGates_spec data C hw
  obtain ⟨o1, o2, o3⟩ := hT2 (C.gates.length - 1) (by omega) none (some (Fin.last data.b))
  have hout : ((substGates data C).2.getLastD fun _ _ => 0) none (some (Fin.last data.b)) =
      ((substGates data C).2.getD (C.gates.length - 1) fun _ _ => 0) none
        (some (Fin.last data.b)) := by
    rw [getLastD_eq_getD, hT1]
  rw [← hout] at o1 o2 o3
  set r := substGates data C with hr
  set out := (r.2.getLastD fun _ _ => 0) none (some (Fin.last data.b)) with hout'
  have hER : extractRight C data =
      ⟨(r.1 ++ [Gate.const data.c⁻¹]) ++ [Gate.mul r.1.length out]⟩ := by
    rw [extractRight, if_neg (by omega), List.append_assoc]; rfl
  rw [hER]
  refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
  · apply WFL_snoc _ _ (WFL_snoc _ (Gate.const _) hW trivial)
    simp only [Gate.OperandsBelow, List.length_append, List.length_singleton]; omega
  · rw [eval_mk, runF_getLastD]
    show vv (r.1 ++ [Gate.const data.c⁻¹]) r.1.length * vv (r.1 ++ [Gate.const data.c⁻¹]) out = _
    rw [vv_last, vv_append _ _ _ o1, o2, eval_eq_vv]; rfl
  · show ((r.1 ++ [Gate.const data.c⁻¹]) ++ [Gate.mul r.1.length out]).length ≤ _
    simp only [List.length_append, List.length_singleton]
    have := arith C.gates.length data.b hs hb
    show r.1.length + 1 + 1 ≤ 47 * C.gates.length * data.b ^ 3
    omega
  · rw [synDeg_mk, runF_getLastD]
    show dd (r.1 ++ [Gate.const data.c⁻¹]) r.1.length + dd (r.1 ++ [Gate.const data.c⁻¹]) out ≤ _
    rw [dd_last, dd_append _ _ _ o1, synDeg_eq_dd]
    simp only [Gate.synDegree, zero_add]; exact o3

theorem main_zero (C : Circuit F X) (data : CofactorData F X) (hC : C.WellFormed)
    (hb : data.b = 0) :
    (extractRight C data).WellFormed ∧
    (extractRight C data).eval = algebraMap F (FreeAlgebra F X) data.c⁻¹ * C.eval ∧
    (extractRight C data).size = C.size + 2 ∧
    (extractRight C data).synDeg ≤ C.synDeg := by
  obtain ⟨hne, hw⟩ := hC
  have hs : 1 ≤ C.gates.length := List.length_pos_of_ne_nil hne
  have hER : extractRight C data =
      ⟨(C.gates ++ [Gate.const data.c⁻¹]) ++ [Gate.mul C.gates.length (C.gates.length - 1)]⟩ := by
    rw [extractRight, if_pos hb, List.append_assoc]; rfl
  rw [hER]
  refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
  · apply WFL_snoc _ _ (WFL_snoc _ (Gate.const _) hw trivial)
    simp only [Gate.OperandsBelow, List.length_append, List.length_singleton]; omega
  · rw [eval_mk, runF_getLastD]
    show vv (C.gates ++ [Gate.const data.c⁻¹]) C.gates.length *
      vv (C.gates ++ [Gate.const data.c⁻¹]) (C.gates.length - 1) = _
    rw [vv_last, vv_append _ _ _ (by omega), eval_eq_vv]; rfl
  · show ((C.gates ++ [Gate.const data.c⁻¹]) ++ _).length = C.gates.length + 2
    simp
  · rw [synDeg_mk, runF_getLastD]
    show dd (C.gates ++ [Gate.const data.c⁻¹]) C.gates.length +
      dd (C.gates ++ [Gate.const data.c⁻¹]) (C.gates.length - 1) ≤ _
    rw [dd_last, dd_append _ _ _ (by omega), synDeg_eq_dd]
    simp [Gate.synDegree]

end

end NCFactorClosure607.Circuits.ER

open NCFactorClosure607.Circuits.ER in
theorem solution :
    (∃ K : ℕ, ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X)
        (data : CofactorData F X),
        C.WellFormed → 1 ≤ data.b →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval =
            algebraMap F (FreeAlgebra F X) data.c⁻¹ *
              data.substMatrix C.eval none (some (Fin.last data.b)) ∧
          (extractRight C data).size ≤ K * C.size * data.b ^ 3 ∧
          (extractRight C data).synDeg ≤ C.synDeg) ∧
    (∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X) (data : CofactorData F X),
        C.WellFormed → data.b = 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = algebraMap F (FreeAlgebra F X) data.c⁻¹ * C.eval ∧
          (extractRight C data).size = C.size + 2 ∧
          (extractRight C data).synDeg ≤ C.synDeg) :=
  ⟨⟨47, fun _ _ _ C data hC hb => main_pos C data hC hb⟩,
    fun _ _ _ C data hC hb => main_zero C data hC hb⟩
