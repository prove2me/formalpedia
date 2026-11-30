-- Prove2me | Definitions.hex_6c.hex_a1.Def_CommutativeRankNC_Approximation_UC_Sem
-- name    : CommutativeRankNC_Approximation_UC_Sem
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:16.494966+00:00
-- url     : https://prove2.me/theorems/6ca17de4-65c5-4895-8de5-03a582ae273a
-- title:
--   Semantics and depth calculus of array programs
-- statement:
--   Evaluation and depth calculus for the array programs of `UC`.
--
--   For an array program $P$ and an input $x$, the value of every array element equals its gate body evaluated on the values of the referenced wires (input bits or earlier elements), and the depth of every element is at most one more than the maximal depth of the wires it reads. The output of `circuitOf P` on $x$ is the list of values of the output array, and the depth of the family is bounded by one plus the maximal depth of the output elements.
--
--   These unfolding rules are the interface through which circuit components are verified.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_37.hex_23.Def_CommutativeRankNC_Approximation_UC
section
namespace CommutativeRankNC.Approximation
namespace UC
open KarpLiptonOM
def gstep (vals : List Bool) (g : Gate) : List Bool :=
  vals ++ [match g with
      | .const b => b
      | .not i => !(vals.getD i false)
      | .and i j => vals.getD i false && vals.getD j false
      | .or i j => vals.getD i false || vals.getD j false]
def wires (P : Prog) (x : List Bool) : List Bool := (gatesN P x.length).foldl gstep x
def declAt (P : Prog) (a : ℕ) : Decl := P.decls.getD a ⟨[], .const false⟩
def val (P : Prog) (x : List Bool) (a : ℕ) (idx : List ℕ) : Bool :=
  (wires P x).getD (offN P x.length a + lin ((declAt P a).dimsN x.length) idx) false
def refVal (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (r : Ref) : Bool :=
  match r.resolve P x.length a cur σ with
  | some w => (wires P x).getD w false
  | none => false
def bodyVal (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) : Body → Bool
  | .const b => b
  | .not r =>
    match r.resolve P x.length a cur σ with
    | some w => !((wires P x).getD w false)
    | none => false
  | .and r s =>
    match r.resolve P x.length a cur σ, s.resolve P x.length a cur σ with
    | some i, some j => (wires P x).getD i false && (wires P x).getD j false
    | _, _ => false
  | .or r s =>
    match r.resolve P x.length a cur σ, s.resolve P x.length a cur σ with
    | some i, some j => (wires P x).getD i false || (wires P x).getD j false
    | _, _ => false
  | .ite e₁ e₂ t f =>
    if e₁.eval x.length σ < e₂.eval x.length σ then bodyVal P x a cur σ t
    else bodyVal P x a cur σ f
def depths (P : Prog) (N : ℕ) : List ℕ :=
  (gatesN P N).foldl (fun ds g => ds ++ [gateDepth ds g]) (List.replicate N 0)
def dep (P : Prog) (N a : ℕ) (idx : List ℕ) : ℕ :=
  (depths P N).getD (offN P N a + lin ((declAt P a).dimsN N) idx) 0
def refDep (P : Prog) (N a cur : ℕ) (σ : List ℕ) (r : Ref) : ℕ :=
  match r.resolve P N a cur σ with
  | some w => (depths P N).getD w 0
  | none => 0
def bodyDep (P : Prog) (N a cur : ℕ) (σ : List ℕ) : Body → ℕ
  | .const _ => 0
  | .not r => refDep P N a cur σ r + 1
  | .and r s => max (refDep P N a cur σ r) (refDep P N a cur σ s) + 1
  | .or r s => max (refDep P N a cur σ r) (refDep P N a cur σ s) + 1
  | .ite e₁ e₂ t f =>
    if e₁.eval N σ < e₂.eval N σ then bodyDep P N a cur σ t else bodyDep P N a cur σ f
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
open KarpLiptonOM
theorem sem_flat_get {α : Type*} (L : List (List α)) (a : ℕ) (ha : a < L.length) (j : ℕ)
    (hj : j < L[a].length) :
    L.flatten[((L.take a).map List.length).sum + j]? = some L[a][j] := by
  induction L generalizing a with
  | nil => simp at ha
  | cons l L ih =>
    cases a with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
      simp only [List.getElem_cons_zero] at hj ⊢
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    | succ a =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
      simp only [List.getElem_cons_succ] at hj ⊢
      rw [List.getElem?_append_right (by omega)]
      have := ih a (by simpa using ha) hj
      rw [← this]; congr 1; omega
theorem sem_flat_exists {α : Type*} (L : List (List α)) (k : ℕ) (hk : k < L.flatten.length) :
    ∃ a j, ∃ ha : a < L.length, j < L[a].length ∧ k = ((L.take a).map List.length).sum + j := by
  induction L generalizing k with
  | nil => simp at hk
  | cons l L ih =>
    by_cases h : k < l.length
    · exact ⟨0, k, by simp, by simpa using h, by simp⟩
    · simp only [List.flatten_cons, List.length_append] at hk
      obtain ⟨a, j, ha, hj, hk'⟩ := ih (k - l.length) (by omega)
      refine ⟨a + 1, j, by simpa using ha, by simpa using hj, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
theorem sem_sum_take_mono (l : List ℕ) (i j : ℕ) (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have h1 : (l.take j).take i = l.take i := by rw [List.take_take]; congr 1; omega
  have h2 := List.take_append_drop i (l.take j)
  rw [h1] at h2
  calc (l.take i).sum ≤ (l.take i).sum + ((l.take j).drop i).sum := Nat.le_add_right _ _
    _ = (l.take j).sum := by rw [← List.sum_append, h2]
theorem sem_sum_take_succ (l : List ℕ) (b : ℕ) (hb : b < l.length) :
    (l.take (b + 1)).sum = (l.take b).sum + l[b] := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hb]; simp
theorem indices_length (ds : List ℕ) : (indices ds).length = ds.prod := by
  induction ds with
  | nil => simp [indices]
  | cons d ds ih =>
    simp only [indices, List.flatMap_def, List.length_flatten, List.map_map, List.prod_cons]
    have : (List.map (List.length ∘ fun i => List.map (fun x => i :: x) (indices ds))
        (List.range d)) = List.replicate d ds.prod := by
      apply List.ext_getElem <;> simp [ih]
    rw [this, List.sum_replicate, smul_eq_mul]
private def indL (d : ℕ) (ds : List ℕ) : List (List (List ℕ)) :=
  (List.range d).map fun i => (indices ds).map (i :: ·)
private theorem indL_take (d : ℕ) (ds : List ℕ) (i : ℕ) (hi : i ≤ d) :
    (((indL d ds).take i).map List.length).sum = i * ds.prod := by
  have : ((indL d ds).take i).map List.length = List.replicate i ds.prod := by
    apply List.ext_getElem
    · simp [indL]; omega
    · intro n h1 h2; simp [indL, indices_length]
  rw [this, List.sum_replicate, smul_eq_mul]
theorem indices_lin (ds idx : List ℕ) (h : List.Forall₂ (· < ·) idx ds) :
    lin ds idx < ds.prod ∧ (indices ds)[lin ds idx]? = some idx := by
  induction h with
  | nil => simp [lin, indices]
  | @cons i d is ds hid hrest ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hlin : lin (d :: ds) (i :: is) = i * ds.prod + lin ds is := by simp [lin]
    rw [hlin]
    have hpos : 0 < ds.prod := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.prod_cons]
      calc i * ds.prod + lin ds is < i * ds.prod + ds.prod := by omega
        _ = (i + 1) * ds.prod := by ring
        _ ≤ d * ds.prod := Nat.mul_le_mul_right _ hid
    · have hi : i < (indL d ds).length := by simp [indL, hid]
      have hj : lin ds is < ((indL d ds)[i]).length := by simp [indL, indices_length, ih1]
      have := sem_flat_get (indL d ds) i hi (lin ds is) hj
      rw [indL_take d ds i hid.le] at this
      have e : indices (d :: ds) = (indL d ds).flatten := by simp [indices, indL, List.flatMap_def]
      rw [e, this]
      have hj' : lin ds is < (indices ds).length := by rw [indices_length]; exact ih1
      simp only [indL, List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem hj'] at ih2
      simp at ih2; simp [ih2]
theorem indices_get (ds : List ℕ) (j : ℕ) (idx : List ℕ) (h : (indices ds)[j]? = some idx) :
    lin ds idx = j ∧ List.Forall₂ (· < ·) idx ds := by
  induction ds generalizing j idx with
  | nil =>
    cases j with
    | zero =>
      simp [indices] at h
      subst h; simp [lin]
    | succ j => simp [indices] at h
  | cons d ds ih =>
    have e : indices (d :: ds) = (indL d ds).flatten := by simp [indices, indL, List.flatMap_def]
    rw [e] at h
    have hk : j < (indL d ds).flatten.length := by
      rcases List.getElem?_eq_some_iff.mp h with ⟨hh, _⟩; exact hh
    obtain ⟨a, j', ha, hj', hk'⟩ := sem_flat_exists _ j hk
    have hg := sem_flat_get _ a ha j' hj'
    rw [← hk', h] at hg
    have had : a < d := by simpa [indL] using ha
    rw [indL_take d ds a had.le] at hk'
    have hj'' : j' < (indices ds).length := by simpa [indL] using hj'
    simp only [indL, List.getElem_map, List.getElem_range] at hg
    injection hg with hg
    subst hg
    obtain ⟨h1, h2⟩ := ih j' _ (List.getElem?_eq_getElem hj'')
    refine ⟨?_, List.Forall₂.cons had h2⟩
    simp [lin, h1, hk']
theorem indices_mem_iff (ds idx : List ℕ) :
    idx ∈ indices ds ↔ List.Forall₂ (· < ·) idx ds := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem h
    exact (indices_get ds j idx (by rw [List.getElem?_eq_getElem hj, hj'])).2
  · intro h
    exact List.mem_of_getElem? (indices_lin ds idx h).2
theorem sem_foldl_app_len {α : Type*} (F : List α → Gate → α) (gs : List Gate) (l : List α) :
    (gs.foldl (fun v g => v ++ [F v g]) l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih => simp [ih]; omega
theorem sem_foldl_app_prefix {α : Type*} (F : List α → Gate → α) (gs : List Gate) (l : List α) :
    ∃ t, gs.foldl (fun v g => v ++ [F v g]) l = l ++ t := by
  induction gs generalizing l with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (l ++ [F l g])
    exact ⟨[F l g] ++ t, by simp [ht]⟩
theorem sem_foldl_app_get {α : Type*} (F : List α → Gate → α)
    (hloc : ∀ (l m : List α) (g : Gate), (∀ i ∈ g.refs, i < l.length) → F (l ++ m) g = F l g)
    (gs : List Gate) (l : List α) (k : ℕ) (hk : k < gs.length)
    (hwf : ∀ i ∈ gs[k].refs, i < l.length + k) :
    (gs.foldl (fun v g => v ++ [F v g]) l)[l.length + k]? =
      some (F (gs.foldl (fun v g => v ++ [F v g]) l) gs[k]) := by
  have hs : gs = gs.take k ++ gs[k] :: gs.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  set A := (gs.take k).foldl (fun v g => v ++ [F v g]) l with hA
  have hAl : A.length = l.length + k := by
    rw [hA, sem_foldl_app_len]; simp; omega
  have hfull : gs.foldl (fun v g => v ++ [F v g]) l =
      (gs.drop (k+1)).foldl (fun v g => v ++ [F v g]) (A ++ [F A gs[k]]) := by
    conv_lhs => rw [hs]
    rw [List.foldl_append]; rfl
  obtain ⟨t, ht⟩ := sem_foldl_app_prefix F (gs.drop (k+1)) (A ++ [F A gs[k]])
  rw [hfull, ht]
  have e1 : (A ++ [F A gs[k]] ++ t)[l.length + k]? = some (F A gs[k]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp [hAl]
  rw [e1, List.append_assoc, hloc A _ gs[k] (by rw [hAl]; exact hwf)]
theorem sem_foldl_app_get_lt {α : Type*} (F : List α → Gate → α) (gs : List Gate) (l : List α)
    (i : ℕ) (hi : i < l.length) :
    (gs.foldl (fun v g => v ++ [F v g]) l)[i]? = l[i]? := by
  obtain ⟨t, ht⟩ := sem_foldl_app_prefix F gs l
  rw [ht, List.getElem?_append_left hi]
def gev (vals : List Bool) : Gate → Bool
  | .const b => b
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false
theorem gstep_eq : gstep = fun v g => v ++ [gev v g] := by
  funext v g; cases g <;> rfl
theorem sem_getD_app {α : Type*} (l m : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem gev_loc (l m : List Bool) (g : Gate) (h : ∀ i ∈ g.refs, i < l.length) :
    gev (l ++ m) g = gev l g := by
  cases g with
  | const b => rfl
  | not i => simp only [gev]; rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs]))]
  | and i j =>
    simp only [gev]
    rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs])), sem_getD_app _ _ j _ (h j (by simp [Gate.refs]))]
  | or i j =>
    simp only [gev]
    rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs])), sem_getD_app _ _ j _ (h j (by simp [Gate.refs]))]
theorem gateDepth_loc (l m : List ℕ) (g : Gate) (h : ∀ i ∈ g.refs, i < l.length) :
    gateDepth (l ++ m) g = gateDepth l g := by
  cases g with
  | const b => rfl
  | not i => simp only [gateDepth]; rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs]))]
  | and i j =>
    simp only [gateDepth]
    rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs])), sem_getD_app _ _ j _ (h j (by simp [Gate.refs]))]
  | or i j =>
    simp only [gateDepth]
    rw [sem_getD_app _ _ i _ (h i (by simp [Gate.refs])), sem_getD_app _ _ j _ (h j (by simp [Gate.refs]))]
def gL (P : Prog) (N : ℕ) : List (List Gate) :=
  (P.decls.zipIdx).map fun da =>
    (indices (da.1.dimsN N)).map fun idx => da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx
theorem gatesN_eq (P : Prog) (N : ℕ) : gatesN P N = (gL P N).flatten := by
  simp [gatesN, gL, List.flatMap_def]
theorem gL_length (P : Prog) (N : ℕ) : (gL P N).length = P.decls.length := by simp [gL]
theorem declAt_eq (P : Prog) (a : ℕ) (ha : a < P.decls.length) : declAt P a = P.decls[a] := by
  simp [declAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
theorem gL_get (P : Prog) (N a : ℕ) (ha : a < (gL P N).length) :
    (gL P N)[a] = (indices ((declAt P a).dimsN N)).map fun idx =>
      (declAt P a).body.gate P N a (lin ((declAt P a).dimsN N) idx) idx := by
  have ha' : a < P.decls.length := by simpa [gL_length] using ha
  simp [gL, declAt_eq P a ha']
theorem gL_map_length (P : Prog) (N : ℕ) :
    (gL P N).map List.length = P.decls.map (Decl.sizeN · N) := by
  apply List.ext_getElem
  · simp [gL]
  · intro n h1 h2
    simp only [List.getElem_map]
    have hn : n < (gL P N).length := by simpa using h1
    rw [gL_get P N n hn]
    have hn' : n < P.decls.length := by simpa [gL_length] using hn
    simp [indices_length, Decl.sizeN, declAt_eq P n hn']
theorem gatesN_length (P : Prog) (N : ℕ) :
    (gatesN P N).length = (P.decls.map (Decl.sizeN · N)).sum := by
  rw [gatesN_eq, List.length_flatten, gL_map_length]
theorem gL_take_sum (P : Prog) (N a : ℕ) :
    (((gL P N).take a).map List.length).sum = offN P N a - N := by
  rw [List.map_take, gL_map_length, offN, List.map_take]; omega
theorem offN_add_size_le (P : Prog) (N a : ℕ) (ha : a < P.decls.length) :
    offN P N a + (declAt P a).sizeN N ≤ N + (gatesN P N).length := by
  rw [gatesN_length, offN, declAt_eq P a ha]
  have h1 := sem_sum_take_succ (P.decls.map (Decl.sizeN · N)) a (by simpa using ha)
  have h2 := sem_sum_take_mono (P.decls.map (Decl.sizeN · N)) (a+1) P.decls.length (by omega)
  have h3 : ((P.decls.map (Decl.sizeN · N)).take P.decls.length).sum =
      (P.decls.map (Decl.sizeN · N)).sum := by rw [List.take_of_length_le (by simp)]
  simp only [List.map_take, List.getElem_map] at h1 h2 h3 ⊢
  omega
theorem offN_mono (P : Prog) (N a b : ℕ) (h : a ≤ b) : offN P N a ≤ offN P N b := by
  simp only [offN]
  have := sem_sum_take_mono (P.decls.map (Decl.sizeN · N)) a b h
  simp only [List.map_take] at this ⊢; omega
theorem offN_succ_le (P : Prog) (N b a : ℕ) (hb : b < P.decls.length) (h : b < a) :
    offN P N b + (declAt P b).sizeN N ≤ offN P N a := by
  have h1 := sem_sum_take_succ (P.decls.map (Decl.sizeN · N)) b (by simpa using hb)
  have h2 := sem_sum_take_mono (P.decls.map (Decl.sizeN · N)) (b+1) a (by omega)
  simp only [offN, declAt_eq P b hb]
  simp only [List.map_take, List.getElem_map] at h1 h2 ⊢
  omega
theorem le_offN (P : Prog) (N a : ℕ) : N ≤ offN P N a := by simp [offN]
theorem gatesN_pos (P : Prog) (N a : ℕ) (idx : List ℕ) (ha : a < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P a).dimsN N)) :
    (gatesN P N)[(offN P N a - N) + lin ((declAt P a).dimsN N) idx]? =
      some ((declAt P a).body.gate P N a (lin ((declAt P a).dimsN N) idx) idx) := by
  have ha' : a < (gL P N).length := by rwa [gL_length]
  obtain ⟨h1, h2⟩ := indices_lin _ _ hidx
  have hj : lin ((declAt P a).dimsN N) idx < ((gL P N)[a]).length := by
    rw [gL_get P N a ha']; simp [indices_length, h1]
  have := sem_flat_get (gL P N) a ha' _ hj
  rw [gL_take_sum] at this
  rw [gatesN_eq, this]
  congr 1
  rw [List.getElem_of_eq (gL_get P N a ha')]
  simp only [List.getElem_map]
  have hl : lin ((declAt P a).dimsN N) idx < (indices ((declAt P a).dimsN N)).length := by
    rw [indices_length]; exact h1
  rw [List.getElem?_eq_getElem hl] at h2
  simp at h2; simp [h2]
theorem resolve_lt (P : Prog) (N a cur : ℕ) (σ : List ℕ) (r : Ref) (w : ℕ)
    (h : r.resolve P N a cur σ = some w) : w < offN P N a + cur := by
  cases r with
  | inp e =>
    simp only [Ref.resolve] at h
    split_ifs at h with h1
    injection h with h; subst h
    have := le_offN P N a; omega
  | arr b es =>
    simp only [Ref.resolve] at h
    split at h
    · simp at h
    · rename_i d hd
      split_ifs at h with h1
      injection h with h; subst h
      obtain ⟨hb, hdb⟩ := List.getElem?_eq_some_iff.mp hd
      have hdecl : declAt P b = d := by rw [declAt_eq P b hb, hdb]
      have hl := (indices_lin _ _ h1.1).1
      rcases h1.2 with h2 | ⟨rfl, h2⟩
      · have := offN_succ_le P N b a hb h2
        rw [hdecl, Decl.sizeN] at this
        have := offN_mono P N a a le_rfl
        omega
      · omega
theorem body_gate_refs (P : Prog) (N a cur : ℕ) (σ : List ℕ) (B : ℕ)
    (H : ∀ (r : Ref) (w : ℕ), r.resolve P N a cur σ = some w → w < B) :
    ∀ body : Body, ∀ i ∈ (body.gate P N a cur σ).refs, i < B := by
  intro body
  induction body with
  | const b => simp [Body.gate, Gate.refs]
  | not r =>
    cases hr : r.resolve P N a cur σ with
    | none => simp [Body.gate, hr, Gate.refs]
    | some w => simp only [Body.gate, hr, Gate.refs]; simpa using H r w hr
  | and r t =>
    cases hr : r.resolve P N a cur σ <;> cases ht : t.resolve P N a cur σ <;>
      simp only [Body.gate, hr, ht, Gate.refs] <;> simp
    rename_i w1 w2
    exact ⟨H r w1 hr, H t w2 ht⟩
  | or r t =>
    cases hr : r.resolve P N a cur σ <;> cases ht : t.resolve P N a cur σ <;>
      simp only [Body.gate, hr, ht, Gate.refs] <;> simp
    rename_i w1 w2
    exact ⟨H r w1 hr, H t w2 ht⟩
  | ite e₁ e₂ t f iht ihf =>
    simp only [Body.gate]; split_ifs
    · exact iht
    · exact ihf
theorem gatesN_wf (P : Prog) (N : ℕ) :
    ∀ (k : ℕ) (hk : k < (gatesN P N).length), ∀ i ∈ ((gatesN P N)[k]).refs, i < N + k := by
  intro k hk i hi
  have hk' : k < (gL P N).flatten.length := by rwa [← gatesN_eq]
  obtain ⟨a, j, ha, hj, hkj⟩ := sem_flat_exists _ k hk'
  have ha' : a < P.decls.length := by rwa [gL_length] at ha
  rw [gL_take_sum] at hkj
  have hj' : j < (indices ((declAt P a).dimsN N)).length := by
    rw [gL_get P N a ha] at hj; simpa using hj
  obtain ⟨hlin, hfa⟩ := indices_get _ j _ (List.getElem?_eq_getElem hj')
  have hpos := gatesN_pos P N a _ ha' hfa
  rw [hlin, ← hkj, List.getElem?_eq_getElem hk] at hpos
  injection hpos with hpos
  rw [hpos] at hi
  have := body_gate_refs P N a j _ (offN P N a + j)
    (fun r w h => resolve_lt P N a j (indices ((declAt P a).dimsN N))[j] r w h) _ i hi
  have := le_offN P N a
  omega
theorem sanitize_id (N : ℕ) (gs : List Gate)
    (h : ∀ (k : ℕ) (hk : k < gs.length), ∀ i ∈ (gs[k]).refs, i < N + k) : sanitize N gs = gs := by
  apply List.ext_getElem
  · simp [sanitize]
  · intro k h1 h2
    simp only [sanitize, List.getElem_mapIdx]
    rw [if_pos (h k h2)]
theorem sanitize_gatesN (P : Prog) (N w : ℕ) (hw : w < N + (gatesN P N).length) :
    sanitize N (gatesN P N ++ [.or w w]) = gatesN P N ++ [.or w w] := by
  apply sanitize_id
  intro k hk i hi
  by_cases hk' : k < (gatesN P N).length
  · rw [List.getElem_append_left hk'] at hi
    exact gatesN_wf P N k hk' i hi
  · have : k = (gatesN P N).length := by simp at hk; omega
    subst this
    rw [List.getElem_append_right (le_refl _)] at hi
    simp [Gate.refs] at hi
    omega
theorem sanitize_gatesN' (P : Prog) (N : ℕ) : sanitize N (gatesN P N) = gatesN P N :=
  sanitize_id N _ (gatesN_wf P N)
theorem wires_eq (P : Prog) (x : List Bool) :
    wires P x = (gatesN P x.length).foldl (fun v g => v ++ [gev v g]) x := by
  rw [wires, gstep_eq]
theorem wires_length (P : Prog) (x : List Bool) :
    (wires P x).length = x.length + (gatesN P x.length).length := by
  rw [wires_eq, sem_foldl_app_len]
theorem wires_input_proof (P : Prog) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (wires P x).getD w false = x.getD w false := by
  rw [wires_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    sem_foldl_app_get_lt _ _ _ _ hw]
theorem wires_arr_proof (P : Prog) (x : List Bool) (b : ℕ) (idx : List ℕ)
    (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P b).dimsN x.length)) :
    (wires P x).getD (offN P x.length b + lin ((declAt P b).dimsN x.length) idx) false =
      val P x b idx := rfl
theorem bodyVal_eq_gev (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) (body : Body) :
    gev (wires P x) (body.gate P x.length a cur σ) = bodyVal P x a cur σ body := by
  induction body with
  | const b => rfl
  | not r =>
    cases hr : r.resolve P x.length a cur σ <;> simp [Body.gate, bodyVal, hr, gev]
  | and r t =>
    cases hr : r.resolve P x.length a cur σ <;> cases ht : t.resolve P x.length a cur σ <;>
      simp [Body.gate, bodyVal, hr, ht, gev]
  | or r t =>
    cases hr : r.resolve P x.length a cur σ <;> cases ht : t.resolve P x.length a cur σ <;>
      simp [Body.gate, bodyVal, hr, ht, gev]
  | ite e₁ e₂ t f iht ihf =>
    simp only [Body.gate, bodyVal]; split_ifs
    · exact iht
    · exact ihf
theorem val_unfold_proof (P : Prog) (x : List Bool) (a : ℕ) (idx : List ℕ)
    (ha : a < P.decls.length) (hidx : idx ∈ indices ((declAt P a).dimsN x.length)) :
    val P x a idx = bodyVal P x a (lin ((declAt P a).dimsN x.length) idx) idx (declAt P a).body := by
  rw [indices_mem_iff] at hidx
  have hpos := gatesN_pos P x.length a idx ha hidx
  set k := offN P x.length a - x.length + lin ((declAt P a).dimsN x.length) idx with hk
  have hkl : k < (gatesN P x.length).length := by
    rcases List.getElem?_eq_some_iff.mp hpos with ⟨h, _⟩; exact h
  rw [List.getElem?_eq_getElem hkl] at hpos
  injection hpos with hpos
  have hoff := le_offN P x.length a
  have hw : offN P x.length a + lin ((declAt P a).dimsN x.length) idx = x.length + k := by omega
  have hwf : ∀ i ∈ ((gatesN P x.length)[k]).refs, i < x.length + k := by
    have := gatesN_wf P x.length k hkl; exact this
  have := sem_foldl_app_get gev gev_loc (gatesN P x.length) x k hkl hwf
  rw [val, hw, wires_eq, List.getD_eq_getElem?_getD, this, Option.getD_some, hpos,
    ← wires_eq, bodyVal_eq_gev]
theorem eval_eq {N : ℕ} (C : Circuit N) (x : List Bool) :
    C.eval x = ((C.gates.foldl gstep x).drop x.length).getLastD false := rfl
theorem out_valid (P : Prog) (N j : ℕ) (hj : j < outSize P N) :
    P.out < P.decls.length ∧ offN P N P.out + j < N + (gatesN P N).length := by
  unfold outSize at hj
  split at hj
  · rename_i d hd
    obtain ⟨hb, hdb⟩ := List.getElem?_eq_some_iff.mp hd
    refine ⟨hb, ?_⟩
    have := offN_add_size_le P N P.out hb
    rw [declAt_eq P _ hb, hdb] at this
    omega
  · omega
theorem booleanEval_circuitOf_proof (P : Prog) (x : List Bool) :
    booleanEval (circuitOf P x.length) x =
      (List.range (outSize P x.length)).map fun j =>
        (wires P x).getD (offN P x.length P.out + j) false := by
  simp only [booleanEval, circuitOf, List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  obtain ⟨_, hw⟩ := out_valid P x.length j hj
  simp only [Function.comp, eval_eq, mkCircuit]
  rw [sanitize_gatesN P x.length _ hw, List.foldl_append]
  have hlen := wires_length P x
  change ((wires P x ++ [gev (wires P x) (.or _ _)]).drop x.length).getLastD false = _
  rw [List.drop_append_of_le_length (by omega)]
  simp [gev]
theorem depths_length (P : Prog) (N : ℕ) : (depths P N).length = N + (gatesN P N).length := by
  rw [depths, sem_foldl_app_len]; simp
theorem depths_input_proof (P : Prog) (N w : ℕ) (hw : w < N) : (depths P N).getD w 0 = 0 := by
  rw [depths, List.getD_eq_getElem?_getD, sem_foldl_app_get_lt _ _ _ _ (by simpa using hw)]
  simp [hw]
theorem depths_arr_proof (P : Prog) (N b : ℕ) (idx : List ℕ) (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P b).dimsN N)) :
    (depths P N).getD (offN P N b + lin ((declAt P b).dimsN N) idx) 0 = dep P N b idx := rfl
theorem body_gateDepth_le (P : Prog) (N a cur : ℕ) (σ : List ℕ) (body : Body) :
    gateDepth (depths P N) (body.gate P N a cur σ) ≤ bodyDep P N a cur σ body := by
  induction body with
  | const b => simp [Body.gate, gateDepth, bodyDep]
  | not r =>
    cases hr : r.resolve P N a cur σ <;> simp [Body.gate, bodyDep, refDep, hr, gateDepth]
  | and r t =>
    cases hr : r.resolve P N a cur σ <;> cases ht : t.resolve P N a cur σ <;>
      simp [Body.gate, bodyDep, refDep, hr, ht, gateDepth]
  | or r t =>
    cases hr : r.resolve P N a cur σ <;> cases ht : t.resolve P N a cur σ <;>
      simp [Body.gate, bodyDep, refDep, hr, ht, gateDepth]
  | ite e₁ e₂ t f iht ihf =>
    simp only [Body.gate, bodyDep]; split_ifs
    · exact iht
    · exact ihf
theorem dep_unfold_le_proof (P : Prog) (N a : ℕ) (idx : List ℕ)
    (ha : a < P.decls.length) (hidx : idx ∈ indices ((declAt P a).dimsN N)) :
    dep P N a idx ≤ bodyDep P N a (lin ((declAt P a).dimsN N) idx) idx (declAt P a).body := by
  rw [indices_mem_iff] at hidx
  have hpos := gatesN_pos P N a idx ha hidx
  set k := offN P N a - N + lin ((declAt P a).dimsN N) idx with hk
  have hkl : k < (gatesN P N).length := by
    rcases List.getElem?_eq_some_iff.mp hpos with ⟨h, _⟩; exact h
  rw [List.getElem?_eq_getElem hkl] at hpos
  injection hpos with hpos
  have hoff := le_offN P N a
  have hw : offN P N a + lin ((declAt P a).dimsN N) idx = (List.replicate N 0).length + k := by
    simp; omega
  have hwf : ∀ i ∈ ((gatesN P N)[k]).refs, i < (List.replicate N 0).length + k := by
    have := gatesN_wf P N k hkl; simpa using this
  have := sem_foldl_app_get gateDepth gateDepth_loc (gatesN P N) (List.replicate N 0) k hkl hwf
  rw [dep, hw]
  unfold depths
  rw [List.getD_eq_getElem?_getD, this, Option.getD_some, hpos]
  exact body_gateDepth_le _ _ _ _ _ _
theorem sem_foldl_max_le (l : List ℕ) (a B : ℕ) (ha : a ≤ B) (h : ∀ y ∈ l, y ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => simpa
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (h y (by simp))) (fun z hz => h z (by simp [hz]))
theorem circuitDepth_circuitOf_le_proof (P : Prog) (N D : ℕ)
    (h : ∀ j < outSize P N, (depths P N).getD (offN P N P.out + j) 0 ≤ D) :
    circuitDepth (circuitOf P N) ≤ D + 1 := by
  unfold circuitDepth
  apply sem_foldl_max_le _ _ _ (Nat.zero_le _)
  intro y hy
  simp only [circuitOf, List.map_map, List.mem_map, List.mem_range] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  obtain ⟨_, hw⟩ := out_valid P N j hj
  simp only [Function.comp, mkCircuit]
  rw [sanitize_gatesN P N _ hw, List.foldl_append]
  have hlen := depths_length P N
  change ((depths P N ++ [gateDepth (depths P N) (.or _ _)]).drop N).getLastD 0 ≤ _
  rw [List.drop_append_of_le_length (by omega)]
  have := h j hj
  rw [List.getD_eq_getElem?_getD] at this
  simp [gateDepth]
  omega
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC
open KarpLiptonOM
theorem val_unfold (P : Prog) (x : List Bool) (a : ℕ) (idx : List ℕ)
    (ha : a < P.decls.length) (hidx : idx ∈ indices ((declAt P a).dimsN x.length)) :
    val P x a idx = bodyVal P x a (lin ((declAt P a).dimsN x.length) idx) idx (declAt P a).body  :=
  @CommutativeRankNC.Approximation.UC.val_unfold_proof P x a idx ha hidx
theorem wires_input (P : Prog) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (wires P x).getD w false = x.getD w false  :=
  @CommutativeRankNC.Approximation.UC.wires_input_proof P x w hw
theorem wires_arr (P : Prog) (x : List Bool) (b : ℕ) (idx : List ℕ)
    (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P b).dimsN x.length)) :
    (wires P x).getD (offN P x.length b + lin ((declAt P b).dimsN x.length) idx) false =
      val P x b idx  :=
  @CommutativeRankNC.Approximation.UC.wires_arr_proof P x b idx hb hidx
theorem booleanEval_circuitOf (P : Prog) (x : List Bool) :
    booleanEval (circuitOf P x.length) x =
      (List.range (outSize P x.length)).map fun j =>
        (wires P x).getD (offN P x.length P.out + j) false  :=
  @CommutativeRankNC.Approximation.UC.booleanEval_circuitOf_proof P x
theorem dep_unfold_le (P : Prog) (N a : ℕ) (idx : List ℕ)
    (ha : a < P.decls.length) (hidx : idx ∈ indices ((declAt P a).dimsN N)) :
    dep P N a idx ≤ bodyDep P N a (lin ((declAt P a).dimsN N) idx) idx (declAt P a).body  :=
  @CommutativeRankNC.Approximation.UC.dep_unfold_le_proof P N a idx ha hidx
theorem depths_input (P : Prog) (N w : ℕ) (hw : w < N) : (depths P N).getD w 0 = 0  :=
  @CommutativeRankNC.Approximation.UC.depths_input_proof P N w hw
theorem depths_arr (P : Prog) (N b : ℕ) (idx : List ℕ) (hb : b < P.decls.length)
    (hidx : List.Forall₂ (· < ·) idx ((declAt P b).dimsN N)) :
    (depths P N).getD (offN P N b + lin ((declAt P b).dimsN N) idx) 0 = dep P N b idx  :=
  @CommutativeRankNC.Approximation.UC.depths_arr_proof P N b idx hb hidx
theorem circuitDepth_circuitOf_le (P : Prog) (N D : ℕ)
    (h : ∀ j < outSize P N, (depths P N).getD (offN P N P.out + j) 0 ≤ D) :
    circuitDepth (circuitOf P N) ≤ D + 1  :=
  @CommutativeRankNC.Approximation.UC.circuitDepth_circuitOf_le_proof P N D h
end CommutativeRankNC.Approximation.UC
end


