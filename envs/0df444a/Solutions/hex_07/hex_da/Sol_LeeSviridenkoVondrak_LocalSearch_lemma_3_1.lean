-- Prove2me | solution 1 for LeeSviridenkoVondrak.LocalSearch.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:40:27.78713+00:00
-- url     : https://prove2.me/submissions/bcb1446f-4877-49fd-ad26-396f1b7f7613

import Theorems.hex_d4.hex_f4.Thm_LeeSviridenkoVondrak_LocalSearch_lemma_1_1
import Theorems.hex_22.hex_17.Thm_LeeSviridenkoVondrak_LocalSearch_lemma_1_2
import Theorems.hex_77.hex_58.Thm_LeeSviridenkoVondrak_LocalSearch_lemma_2_7
import Theorems.hex_ff.hex_22.Thm_LinearOptimization_network_flow_decomposition
import Theorems.hex_5a.hex_44.Thm_LeeSviridenkoVondrak_LocalSearch_lemma_2_2
import Theorems.hex_1a.hex_ac.Thm_MatroidProphetKW_Single_lemma_1_1

open Finset Matroid LinearOptimization
open scoped BigOperators

namespace LeeSviridenkoVondrak.LocalSearch

/-- A cyclic order of distinct vertices, with one arc from each vertex to its successor. -/
private structure OrderedCycle {n : ℕ} (R : Fin n → Fin n → Prop) where
  len : ℕ
  pos : 0 < len
  v : Fin len ↪ Fin n
  edge : ∀ i, R (v i) (v (finRotate len i))

private def OrderedCycle.support {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R) :
    Finset (Fin n) := univ.map P.v

private theorem OrderedCycle.mem_support {n : ℕ} {R : Fin n → Fin n → Prop}
    (P : OrderedCycle R) (x : Fin n) : x ∈ P.support ↔ ∃ i, P.v i = x := by
  simp [OrderedCycle.support]

private theorem OrderedCycle.card_support {n : ℕ} {R : Fin n → Fin n → Prop}
    (P : OrderedCycle R) : P.support.card = P.len := by simp [OrderedCycle.support]

private theorem cycleStep_start {n m : ℕ} {g : Fin m → Fin n × Fin n} {s t : Fin n}
    {l : List (Fin m × Bool)} (h : IsWalkFrom g s t l) :
    ∀ (i : Fin l.length), stepStart g l[i.val] = (walkNodes g s l)[i.val]'(by simp [walkNodes]) := by
  induction l generalizing s with
  | nil => intro i; exact Fin.elim0 i
  | cons a l ih =>
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact h.1
    · exact ih h.2 j

private theorem walkEnd_last {n m : ℕ} {g : Fin m → Fin n × Fin n} {s t : Fin n}
    {l : List (Fin m × Bool)} (h : IsWalkFrom g s t l) : (walkNodes g s l)[l.length]'(by simp [walkNodes]) = t := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih h.2

private theorem extractOrderedCycle {n m : ℕ} {R : Fin n → Fin n → Prop}
    {g : Fin m → Fin n × Fin n} {s : Fin n} {l : List (Fin m × Bool)}
    (h : IsCycle g s l) (hf : ∀ st ∈ l, st.2 = true)
    (hg : ∀ st ∈ l, R (g st.1).1 (g st.1).2) :
    ∃ P : OrderedCycle R, ∀ x, x ∈ P.support ↔ ∃ st ∈ l, (g st.1).1 = x := by
  have hn : 0 < l.length := by cases l <;> simp_all [IsCycle]
  let z := walkNodes g s l
  have hz : z.length = l.length + 1 := by simp [z, walkNodes]
  let v (i : Fin l.length) := z[i.val]'(by omega)
  let w (i : Fin l.length) := l[i.val].1
  have hflag (i : Fin l.length) := hf l[i.val] (List.getElem_mem i.isLt)
  have hsrc (i : Fin l.length) : (g (w i)).1 = v i := by
    have he := cycleStep_start h.2.1 i
    simpa [w, v, z, stepStart, hflag i] using he
  have hdst (i : Fin l.length) : (g (w i)).2 = v (finRotate l.length i) := by
    have hb : (g (w i)).2 = z[i.val+1]'(by omega) := by
      simp [w, z, walkNodes, stepEnd, hflag i]
    rw [hb]
    have hp : (finRotate l.length i).val = if i.val + 1 < l.length then i.val + 1 else 0 := by
      have : NeZero l.length := ⟨Nat.ne_of_gt hn⟩
      rw [finRotate_apply, Fin.add_def, Fin.val_one']
      simp only [Nat.add_mod_mod, apply_ite]
      by_cases hi : i.val + 1 < l.length
      · simp [hi, Nat.mod_eq_of_lt hi]
      · have he : i.val + 1 = l.length := by omega
        simp [he]
    by_cases hi : i.val + 1 < l.length
    · simp only [v, hp, hi, if_true]
    · have he : i.val + 1 = l.length := by omega
      simp only [v, hp, hi, if_false]
      have hlast := walkEnd_last h.2.1
      have heq : z[i.val + 1]'(by omega) = z[l.length]'(by omega) := by congr
      rw [heq, hlast]
      rfl
  have hvi : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    have h0 : z.dropLast.length = l.length := by simp [hz]
    have hne : z.dropLast.Nodup := h.2.2.1
    have hh : z.dropLast[i.val]'(by omega) = z.dropLast[j.val]'(by omega) := by
      simpa only [List.getElem_dropLast] using hij
    exact (List.Nodup.getElem_inj_iff hne).mp hh
  let P : OrderedCycle R := ⟨l.length, hn, ⟨v, hvi⟩, fun i ↦ by
      change R (v i) (v (finRotate l.length i))
      rw [← hsrc, ← hdst]
      exact hg l[i.val] (List.getElem_mem i.isLt)⟩
  refine ⟨P, fun x ↦ ?_⟩
  rw [P.mem_support]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨l[i.val], List.getElem_mem i.isLt, hsrc i⟩
  · rintro ⟨st, hst, rfl⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hst
    exact ⟨⟨i, hi⟩, (hsrc ⟨i, hi⟩).symm.trans (congrArg (fun st : Fin m × Bool ↦ (g st.1).1) e)⟩

/-- Integral circulation decomposition, retaining the number of departures at each vertex. -/
private theorem cycleDecompose {n : ℕ} {ι : Type*} [Fintype ι] (g : ι → Fin n × Fin n)
    {R : Fin n → Fin n → Prop} (hg : ∀ e, R (g e).1 (g e).2)
    (hloop : ∀ e, (g e).1 ≠ (g e).2) (w : ι → ℕ)
    (hw : ∀ x, (∑ e, if (g e).1 = x then w e else 0) = ∑ e, if (g e).2 = x then w e else 0) :
    ∃ m, ∃ P : Fin m → OrderedCycle R,
      ∀ x, (∑ i, if x ∈ (P i).support then (1 : ℕ) else 0) =
        ∑ e, if (g e).1 = x then w e else 0 := by
  classical
  by_cases h0 : w = 0
  · refine ⟨0, Fin.elim0, ?_⟩
    simp [h0]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let arcs := g ∘ e
  let f (i : Fin (Fintype.card ι)) : ℝ := w (e i)
  have hbal (x : Fin n) : (∑ j, if (arcs j).1 = x then f j else 0) =
      ∑ j, if (arcs j).2 = x then f j else 0 := by
    change (∑ j, if (g (e j)).1 = x then (w (e j) : ℝ) else 0) =
      ∑ j, if (g (e j)).2 = x then (w (e j) : ℝ) else 0
    rw [e.sum_comp (fun j ↦ if (g j).1 = x then (w j : ℝ) else 0),
      e.sum_comp (fun j ↦ if (g j).2 = x then (w j : ℝ) else 0)]
    exact_mod_cast hw x
  have hflow : IsCirculation arcs f := by
    funext x
    simp only [incidenceMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, hbal, sub_self]
  have hfn : f ≠ 0 := by
    intro h
    apply h0
    funext j
    have hh : f (e.symm j) = 0 := congrFun h (e.symm j)
    exact_mod_cast (show (w j : ℝ) = 0 by simpa [f] using hh)
  obtain ⟨k, cyc, a, hcyc, hforward, hpos, heq⟩ :=
    (network_flow_decomposition arcs (fun j ↦ hloop (e j)) f (fun j ↦ Nat.cast_nonneg _)
      hflow hfn).2 (fun j ↦ ⟨w (e j), by simp [f]⟩)
  choose s hs using hcyc
  choose P hP using fun j ↦ extractOrderedCycle (hs j) (hforward j) (fun st _ ↦ hg (e st.1))
  have hac (j : Fin k) : ((a j).toNat : ℝ) = (a j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hpos j).le]
  have hsingle (j : Fin k) (x : Fin n) :
      (∑ z, if (arcs z).1 = x then traversalVector (cyc j) z else 0) =
        if x ∈ (P j).support then 1 else 0 := by
    have hp (z : Fin (Fintype.card ι)) : traversalVector (cyc j) z =
        if (z, true) ∈ cyc j then 1 else 0 := by
      have hn : (z, false) ∉ cyc j := by
        intro h
        simpa using hforward j (z, false) h
      simp [traversalVector, hn]
    have huniq (z z' : Fin (Fintype.card ι)) (hz : (z, true) ∈ cyc j)
        (hz' : (z', true) ∈ cyc j) (he : (arcs z).1 = (arcs z').1) : z = z' := by
      obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz
      obtain ⟨i', hi', hz'i⟩ := List.mem_iff_getElem.mp hz'
      have hNi : ((walkNodes arcs (s j) (cyc j)).dropLast)[i]'(by simpa [walkNodes] using hi) =
          (arcs z).1 := by
        simpa only [List.getElem_dropLast, hzi, stepStart, if_true, ↓reduceIte] using
          (cycleStep_start (hs j).2.1 ⟨i, hi⟩).symm
      have hNi' : ((walkNodes arcs (s j) (cyc j)).dropLast)[i']'(by simpa [walkNodes] using hi') =
          (arcs z').1 := by
        simpa only [List.getElem_dropLast, hz'i, stepStart, if_true, ↓reduceIte] using
          (cycleStep_start (hs j).2.1 ⟨i', hi'⟩).symm
      have hiEq := (List.Nodup.getElem_inj_iff (hs j).2.2.1).mp (hNi.trans (he.trans hNi'.symm))
      subst i'
      exact congrArg Prod.fst (hzi.symm.trans hz'i)
    by_cases hx : x ∈ (P j).support
    · obtain ⟨⟨z, flag⟩, hz, hxz⟩ := (hP j x).mp hx
      have hf' : flag = true := hforward j _ hz
      subst flag
      rw [if_pos hx, sum_eq_single z]
      · simp [hp, hxz, hz]
      · intro z' _ hne
        rw [hp]
        by_cases h : (arcs z').1 = x
        · have hh : (z', true) ∉ cyc j := fun hz' ↦ hne (huniq z' z hz' hz (h.trans hxz.symm))
          simp [h, hh]
        · simp [h]
      · simp
    · rw [if_neg hx]
      apply sum_eq_zero
      intro z _
      rw [hp]
      by_cases h : (arcs z).1 = x
      · have hh : (z, true) ∉ cyc j := fun hz ↦ hx ((hP j x).mpr ⟨(z, true), hz, h⟩)
        simp [h, hh]
      · simp [h]
  have hcount (x : Fin n) :
      (∑ j, if x ∈ (P j).support then (a j).toNat else 0) = ∑ z, if (g z).1 = x then w z else 0 := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    simp_rw [hac]
    rw [← e.sum_comp (fun z ↦ if (g z).1 = x then (w z : ℝ) else 0)]
    change _ = ∑ z, if (arcs z).1 = x then f z else 0
    simp_rw [heq]
    calc
      _ = ∑ j, (a j : ℝ) * ∑ z, if (arcs z).1 = x then traversalVector (cyc j) z else 0 := by
        simp [hsingle, mul_ite]
      _ = _ := by
        simp only [mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro z _
        by_cases h : (arcs z).1 = x <;> simp [h]
  let T := Σ j : Fin k, Fin (a j).toNat
  let q : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i ↦ P (q i).1, fun x ↦ ?_⟩
  rw [q.sum_comp (fun i ↦ if x ∈ (P i.1).support then (1 : ℕ) else 0)]
  change (∑ i : Σ j : Fin k, Fin (a j).toNat,
    (fun (j : Fin k) (_ : Fin (a j).toNat) ↦ if x ∈ (P j).support then (1 : ℕ) else 0) i.1 i.2) = _
  rw [Fintype.sum_sigma' (fun (j : Fin k) (_ : Fin (a j).toNat) ↦ if x ∈ (P j).support then (1 : ℕ) else 0)]
  refine Eq.trans ?_ (hcount x)
  apply sum_congr rfl
  intro j _
  by_cases h : x ∈ (P j).support <;> simp [h]


private theorem match_mem_left {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E) {x : Fin n} (hx : x ∈ L) :
    ∃! y, (x,y) ∈ E := h.2.1 x hx

private theorem match_mem_right {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E) {y : Fin n} (hy : y ∈ R) :
    ∃! x, (x,y) ∈ E := h.2.2 y hy

private theorem perfectOfEmbeddings {n j : ℕ} {M : Matroid (Fin n)} {I : Finset (Fin n)}
    (u v : Fin j ↪ Fin n) (h : ∀ i, ExchangeArc M I (u i) (v i)) :
    PerfectMatching M I (univ.map u) (univ.map v) (univ.image (fun i ↦ (u i, v i))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩, mem_map.mpr ⟨i, mem_univ _, rfl⟩, h i⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    refine ⟨v i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨i', _, h'⟩ := mem_image.mp hy
    have he := u.injective (congrArg Prod.fst h')
    subst i'
    exact (congrArg Prod.snd h').symm
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hy
    refine ⟨u i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨i', _, h'⟩ := mem_image.mp hx
    have he := v.injective (congrArg Prod.snd h')
    subst i'
    exact (congrArg Prod.fst h').symm

private theorem perfectMatchingOfIndep {n : ℕ} (M : Matroid (Fin n)) (I J : Finset (Fin n))
    (hI : M.Indep (↑I : Set (Fin n))) (hJ : M.Indep (↑J : Set (Fin n))) (hcard : I.card = J.card) :
    ∃ E, PerfectMatching M I (I \ J) (J \ I) E := by
  classical
  let K := I ∩ J
  let N := M ／ (↑K : Set (Fin n))
  have hK : M.Indep (↑K : Set (Fin n)) := hI.subset (by simp [K])
  have nInd (A : Finset (Fin n)) : N.Indep (↑A : Set (Fin n)) ↔
      Disjoint (↑A : Set (Fin n)) (↑K : Set (Fin n)) ∧ M.Indep (↑(A ∪ K) : Set (Fin n)) := by
    simp [N, hK.contract_indep_iff]
  have hIS : (I \ J) ∪ K = I := by ext x; simp [K]; tauto
  have hJS : (J \ I) ∪ K = J := by ext x; simp [K]; tauto
  have nI : N.Indep (↑(I \ J) : Set (Fin n)) := by
    rw [nInd,hIS]
    refine ⟨?_, hI⟩
    simp only [coe_sdiff, K, coe_inter]; tauto_set
  have nJ : N.Indep (↑(J \ I) : Set (Fin n)) := by
    rw [nInd,hJS]
    refine ⟨?_, hJ⟩
    simp only [coe_sdiff, K, coe_inter]; tauto_set
  have hcards : (J \ I).card = (I \ J).card := by simp [card_sdiff, hcard, inter_comm]
  obtain ⟨φ, hφ⟩ := MatroidProphetKW.Single.lemma_1_1 N (J \ I) (I \ J) nJ nI hcards
  let e := (Finset.equivFin (J \ I)).symm
  let v : Fin (J \ I).card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let u : Fin (J \ I).card ↪ Fin n := (e.trans φ).toEmbedding.trans (Function.Embedding.subtype _)
  have hv : univ.map v = J \ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      exact (e i).prop
    · intro hx
      exact mem_map.mpr ⟨e.symm ⟨x,hx⟩, mem_univ _, by simp [v]⟩
  have hu : univ.map u = I \ J := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      exact (φ (e i)).prop
    · intro hx
      exact mem_map.mpr ⟨(e.trans φ).symm ⟨x,hx⟩, mem_univ _, by simp [u]⟩
  let E := univ.image (fun i ↦ (u i, v i))
  have hE : PerfectMatching M I (univ.map u) (univ.map v) E := by
    apply perfectOfEmbeddings
    intro i
    have hui : u i ∈ I \ J := (φ (e i)).prop
    have hvi : v i ∈ J \ I := (e i).prop
    refine ⟨(mem_sdiff.mp hui).1, (mem_sdiff.mp hvi).2, ?_⟩
    have heq : insert (v i) (I.erase (u i)) = insert (v i) ((I \ J).erase (u i)) ∪ K := by
      ext x
      have hh := (mem_sdiff.mp hui).2
      simp only [mem_insert, mem_union, mem_erase, mem_sdiff, K, mem_inter]
      grind
    rw [heq]
    exact ((nInd _).mp (hφ (e i))).2
  exact ⟨E, Eq.mp (congrArg₂ (fun L R ↦ PerfectMatching M I L R E) hu hv) hE⟩

private theorem match_sum_fst {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E) (x : Fin n) :
    (∑ e ∈ E, if e.1 = x then (1 : ℕ) else 0) = if x ∈ L then 1 else 0 := by
  classical
  by_cases hx : x ∈ L
  · obtain ⟨y, hy, hyu⟩ := match_mem_left h hx
    rw [if_pos hx, sum_eq_single (x,y)]
    · simp
    · intro e he hne
      have ht : e.1 ≠ x := by
        intro h1
        apply hne
        have hh : (x, e.2) ∈ E := by rw [← h1, Prod.eta]; exact he
        exact Prod.ext h1 (hyu _ hh)
      simp [ht]
    · exact fun hz ↦ (hz hy).elim
  · rw [if_neg hx]
    apply sum_eq_zero
    intro e he
    have hne : e.1 ≠ x := fun heq ↦ hx (heq ▸ (h.1 e he).1)
    simp [hne]

private theorem match_sum_snd {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E) (y : Fin n) :
    (∑ e ∈ E, if e.2 = y then (1 : ℕ) else 0) = if y ∈ R then 1 else 0 := by
  classical
  by_cases hy : y ∈ R
  · obtain ⟨x, hx, hxu⟩ := match_mem_right h hy
    rw [if_pos hy, sum_eq_single (x,y)]
    · simp
    · intro e he hne
      have ht : e.2 ≠ y := by
        intro h2
        apply hne
        have hh : (e.1, y) ∈ E := by rw [← h2, Prod.eta]; exact he
        exact Prod.ext (hxu _ hh) h2
      simp [ht]
    · exact fun hz ↦ (hz hx).elim
  · rw [if_neg hy]
    apply sum_eq_zero
    intro e he
    have hne : e.2 ≠ y := fun heq ↦ hy (heq ▸ (h.1 e he).2.1)
    simp [hne]

private theorem cycle_alt {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (i : Fin P.len) :
    P.v (finRotate P.len i) ∈ I ↔ P.v i ∉ I := by
  rcases P.edge i with h | h
  · simp only [h.1, h.2.1, not_true_eq_false, iff_self]
  · simp only [h.1, h.2.1, not_false_eq_true, iff_self]

private def OrderedCycle.arcs {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R) :
    Finset (Fin n × Fin n) := univ.image (fun i ↦ (P.v i, P.v (finRotate P.len i)))

private theorem OrderedCycle.arc_mem {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (e : Fin n × Fin n) : e ∈ P.arcs ↔ ∃ i, (P.v i, P.v (finRotate P.len i)) = e := by
  simp [OrderedCycle.arcs]

private theorem OrderedCycle.arc_ok {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (e : Fin n × Fin n) (he : e ∈ P.arcs) : R e.1 e.2 := by
  obtain ⟨i, rfl⟩ := (P.arc_mem e).mp he
  exact P.edge i

private theorem sum_indicator_emb {α β : Type*} [Fintype α] [DecidableEq β] (v : α ↪ β) (x : β) :
    (∑ i, if v i = x then (1 : ℕ) else 0) = if x ∈ univ.map v then 1 else 0 := by
  classical
  by_cases hx : x ∈ univ.map v
  · obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    rw [if_pos hx, sum_eq_single i]
    · simp
    · intro j _ hj
      simp [v.injective.ne hj]
    · simp
  · rw [if_neg hx]
    apply sum_eq_zero
    intro i _
    have hne : v i ≠ x := fun he ↦ hx (mem_map.mpr ⟨i, mem_univ _, he⟩)
    simp [hne]

private theorem OrderedCycle.sum_fst {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R) (x : Fin n) :
    (∑ z ∈ P.arcs, if z.1 = x then (1 : ℕ) else 0) = if x ∈ P.support then 1 else 0 := by
  unfold OrderedCycle.arcs
  rw [sum_image (fun i _ j _ h ↦ P.v.injective (congrArg Prod.fst h))]
  exact sum_indicator_emb P.v x

private theorem OrderedCycle.sum_snd {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R) (x : Fin n) :
    (∑ z ∈ P.arcs, if z.2 = x then (1 : ℕ) else 0) = if x ∈ P.support then 1 else 0 := by
  unfold OrderedCycle.arcs
  rw [sum_image (fun i _ j _ h ↦ (finRotate P.len).injective (P.v.injective (congrArg Prod.snd h)))]
  rw [Equiv.sum_comp (finRotate P.len) (fun i ↦ if P.v i = x then (1 : ℕ) else 0)]
  exact sum_indicator_emb P.v x

private theorem cyclePerfect {n : ℕ} {I : Finset (Fin n)} {M : Matroid (Fin n)}
    {R : Fin n → Fin n → Prop} (P : OrderedCycle R) (q : Equiv.Perm (Fin P.len))
    (hflip : ∀ i, P.v (q i) ∈ I ↔ P.v i ∉ I)
    (hswap : ∀ i, P.v i ∈ I → ExchangeArc M I (P.v i) (P.v (q i))) :
    PerfectMatching M I (I ∩ P.support) (P.support \ I)
      ((univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v (q i)))) := by
  classical
  let E := (univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v (q i)))
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    have hI := (mem_filter.mp hi).2
    have hO : P.v (q i) ∉ I := fun h ↦ ((hflip i).mp h) hI
    exact ⟨mem_inter.mpr ⟨hI, (P.mem_support _).mpr ⟨i, rfl⟩⟩,
      mem_sdiff.mpr ⟨(P.mem_support _).mpr ⟨q i,rfl⟩, hO⟩, hswap i hI⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (P.mem_support _).mp (mem_inter.mp hx).2
    refine ⟨P.v (q i), mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).1⟩, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨j, _, h⟩ := mem_image.mp hy
    have he := P.v.injective (congrArg Prod.fst h)
    subst j
    exact (congrArg Prod.snd h).symm
  · intro y hy
    obtain ⟨j, rfl⟩ := (P.mem_support _).mp (mem_sdiff.mp hy).1
    let i := q.symm j
    have hi : q i = j := q.apply_symm_apply j
    have hi' : P.v i ∈ I := by
      by_contra hn
      exact (mem_sdiff.mp hy).2 (hi ▸ (hflip i).mpr hn)
    refine ⟨P.v i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi'⟩, by rw [hi]⟩, ?_⟩
    intro x hx
    obtain ⟨j', _, h⟩ := mem_image.mp hx
    have he := q.injective ((P.v.injective (congrArg Prod.snd h)).trans hi.symm)
    subst j'
    exact (congrArg Prod.fst h).symm

private theorem cyclePerfect₁ {n : ℕ} {I : Finset (Fin n)} {M₁ M₂ : Matroid (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) :
    PerfectMatching M₁ I (I ∩ P.support) (P.support \ I)
      ((univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v (finRotate P.len i)))) :=
  cyclePerfect P _ (cycle_alt P) (fun i hI ↦ (P.edge i).resolve_right (fun h ↦ h.2.1 hI))

private theorem cyclePerfect₂ {n : ℕ} {I : Finset (Fin n)} {M₁ M₂ : Matroid (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) :
    PerfectMatching M₂ I (I ∩ P.support) (P.support \ I)
      ((univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v ((finRotate P.len).symm i)))) := by
  apply cyclePerfect P (finRotate P.len).symm
  · intro i
    have h := cycle_alt P ((finRotate P.len).symm i)
    simp only [Equiv.apply_symm_apply] at h
    tauto
  · intro i hI
    have h := P.edge ((finRotate P.len).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.resolve_left (fun h' ↦ h'.2.1 hI)

private theorem matching_eq_of_subset {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E E' : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E)
    (h' : PerfectMatching M I L R E') (hsub : E' ⊆ E) : E' = E := by
  apply Subset.antisymm hsub
  intro e he
  obtain ⟨y, hy, _⟩ := match_mem_left h' (h.1 e he).1
  obtain ⟨z, _, huniq⟩ := match_mem_left h (h.1 e he).1
  have hEq := (huniq y (hsub hy)).trans (huniq e.2 (Prod.eta e ▸ he)).symm
  subst y
  simpa using hy

private def OrderedCycle.offset {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (s : Fin P.len) (j : ℕ) : Fin P.len := ⟨(s.val + j) % P.len, Nat.mod_lt _ P.pos⟩

private theorem OrderedCycle.offset_zero {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (s : Fin P.len) : P.offset s 0 = s := by
  apply Fin.ext
  simp [OrderedCycle.offset, Nat.mod_eq_of_lt s.isLt]

private theorem OrderedCycle.offset_succ {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (s : Fin P.len) (j : ℕ) : P.offset s (j+1) = finRotate P.len (P.offset s j) := by
  have : NeZero P.len := ⟨Nat.ne_of_gt P.pos⟩
  apply Fin.ext
  rw [finRotate_apply, Fin.add_def, Fin.val_one']
  simp [OrderedCycle.offset, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem OrderedCycle.offset_injective {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (s : Fin P.len) {j k : ℕ} (hj : j < P.len) (hk : k < P.len) (h : P.offset s j = P.offset s k) : j = k := by
  have : NeZero P.len := ⟨Nat.ne_of_gt P.pos⟩
  have he (a : Fin P.len) : P.offset s a.val = s + a := by rfl
  have hh : s + ⟨j,hj⟩ = s + ⟨k,hk⟩ := by simpa only [← he] using h
  exact congrArg Fin.val (add_left_cancel hh)

private theorem OrderedCycle.chord {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (i j : Fin P.len) (hne : j ≠ finRotate P.len i) (hR : R (P.v i) (P.v j)) :
    ∃ Q : OrderedCycle R, Q.len < P.len ∧ (P.v i, P.v j) ∈ Q.arcs ∧
      (∀ z ∈ Q.arcs, z ∈ P.arcs ∨ z = (P.v i, P.v j)) := by
  have : NeZero P.len := ⟨Nat.ne_of_gt P.pos⟩
  let d := (i - j).val
  have hdi : P.offset j d = i := by
    change j + (i-j) = i
    abel
  have hm : d+1 < P.len := by
    by_contra! h
    have he : d+1 = P.len := by have := (i - j).isLt; omega
    apply hne
    rw [← hdi, ← P.offset_succ, he]
    apply Fin.ext
    simp [OrderedCycle.offset, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  let v : Fin (d+1) ↪ Fin n := ⟨fun k ↦ P.v (P.offset j k.val), fun a b hab ↦ Fin.ext
    (P.offset_injective j (lt_trans a.isLt hm) (lt_trans b.isLt hm) (P.v.injective hab))⟩
  have hlast : v (Fin.last d) = P.v i := congrArg P.v hdi
  have hzero : v 0 = P.v j := by
    change P.v (P.offset j 0) = P.v j
    rw [P.offset_zero]
  have hedge (k : Fin (d+1)) (hk : k ≠ Fin.last d) :
      (v k, v (finRotate (d+1) k)) ∈ P.arcs := by
    have ha : k.val < d := by
      have hh := k.isLt
      have hnot : k.val ≠ d := fun h ↦ hk (Fin.ext h)
      omega
    rw [P.arc_mem]
    refine ⟨P.offset j k.val, ?_⟩
    rw [finRotate_of_lt ha]
    change (P.v (P.offset j k.val), P.v (finRotate P.len (P.offset j k.val))) =
      (P.v (P.offset j k.val), P.v (P.offset j (k.val+1)))
    rw [P.offset_succ]
  let Q : OrderedCycle R := ⟨d+1, by omega, v, fun k ↦ by
    by_cases hk : k = Fin.last d
    · rw [hk, finRotate_last, hlast, hzero]; exact hR
    · exact P.arc_ok _ (hedge k hk)⟩
  refine ⟨Q,hm, (Q.arc_mem _).mpr ⟨Fin.last d, ?_⟩, ?_⟩
  · change (v (Fin.last d), v (finRotate (d+1) (Fin.last d))) = _
    rw [finRotate_last, hlast, hzero]
  · intro z hz
    obtain ⟨k, rfl⟩ := (Q.arc_mem _).mp hz
    by_cases hk : k = Fin.last d
    · right
      change (v k, v (finRotate (d+1) k)) = _
      rw [hk, finRotate_last, hlast, hzero]
    · exact Or.inl (hedge k hk)

set_option maxHeartbeats 600000 in
private theorem cycleSubdivide {n : ℕ} {R : Fin n → Fin n → Prop}
    (P : OrderedCycle R) (V : Finset (Fin n × Fin n))
    (hV : ∀ z ∈ V, R z.1 z.2)
    (hloop : ∀ x y, R x y → x ≠ y)
    (hv₁ : ∀ x, (∑ z ∈ V, if z.1 = x then (1 : ℕ) else 0) = if x ∈ P.support then 1 else 0)
    (hv₂ : ∀ x, (∑ z ∈ V, if z.2 = x then (1 : ℕ) else 0) = if x ∈ P.support then 1 else 0)
    (i j : Fin P.len) (hne : j ≠ finRotate P.len i) (hVmem : (P.v i, P.v j) ∈ V) :
    ∃ m, ∃ B : Fin m → OrderedCycle R,
      (∀ l, (B l).len < P.len ∧ (B l).support ⊆ P.support) ∧
      ∀ x, (∑ l, if x ∈ (B l).support then (1 : ℕ) else 0) = if x ∈ P.support then 2 else 0 := by
  classical
  obtain ⟨Q, hQ, _, harc⟩ := P.chord i j hne (hV _ hVmem)
  let X := P.arcs ∪ V
  let a (z : X) : ℕ := (if (z : Fin n × Fin n) ∈ P.arcs then 1 else 0) +
                         (if (z : Fin n × Fin n) ∈ V then 1 else 0)
  let c (z : X) : ℕ := if (z : Fin n × Fin n) ∈ Q.arcs then 1 else 0
  have hQsub : Q.arcs ⊆ X := by
    intro z hz
    rcases harc z hz with hz' | rfl
    · exact mem_union_left _ hz'
    · exact mem_union_right _ hVmem
  have hle (z : X) : c z ≤ a z := by
    have hh := z.prop
    simp only [X, mem_union] at hh
    by_cases hz : (z : Fin n × Fin n) ∈ Q.arcs
    · rcases hh with hh | hh <;> simp [a, c, hz, hh]
    · simp [c, hz]
  have countSub (U : Finset (Fin n × Fin n)) (hU : U ⊆ X) (f : Fin n × Fin n → ℕ) :
      (∑ z : X, if (z : Fin n × Fin n) ∈ U then f z else 0) = ∑ z ∈ U, f z := by
    rw [← sum_subtype X (fun _ ↦ Iff.rfl) (fun z ↦ if z ∈ U then f z else 0)]
    rw [← sum_filter]
    congr 1
    ext z
    exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hU h, h⟩⟩
  have hdeg (g : Fin n × Fin n → Fin n) (x : Fin n) :
      (∑ z : X, if g z = x then a z - c z else 0) =
        (∑ z ∈ P.arcs, if g z = x then (1 : ℕ) else 0) +
        (∑ z ∈ V, if g z = x then (1 : ℕ) else 0) -
        (∑ z ∈ Q.arcs, if g z = x then (1 : ℕ) else 0) := by
    have he (U : Finset (Fin n × Fin n)) (hU : U ⊆ X) :
        (∑ z : X, if g z = x then (if (z : Fin n × Fin n) ∈ U then (1 : ℕ) else 0) else 0) =
          ∑ z ∈ U, if g z = x then (1 : ℕ) else 0 := by
      refine Eq.trans ?_ (countSub U hU (fun z ↦ if g z = x then 1 else 0))
      apply sum_congr rfl
      intro z _
      split <;> split <;> simp_all
    have hg' (z : X) : (if g z = x then a z - c z else 0) =
        (if g z = x then a z else 0) - (if g z = x then c z else 0) := by split <;> simp_all
    simp_rw [hg']
    rw [sum_tsub_distrib (univ : Finset X) (f := fun z ↦ if g z = x then a z else 0)
      (g := fun z ↦ if g z = x then c z else 0) (fun z _ ↦ by by_cases hz : g z = x <;> simp [hz, hle])]
    have ha (z : X) : (if g z = x then a z else 0) =
        (if g z = x then (if (z : Fin n × Fin n) ∈ P.arcs then 1 else 0) else 0) +
        (if g z = x then (if (z : Fin n × Fin n) ∈ V then 1 else 0) else 0) := by
      unfold a
      by_cases h : g z = x <;> simp [h]
    simp_rw [ha]
    rw [sum_add_distrib, he _ subset_union_left, he _ subset_union_right]
    exact congrArg (_ - ·) (he _ hQsub)
  obtain ⟨m, A, hA⟩ := cycleDecompose (fun z : X ↦ (z : Fin n × Fin n))
    (fun z ↦ (mem_union.mp z.prop).elim (P.arc_ok z) (hV z))
    (fun z ↦ hloop _ _ ((mem_union.mp z.prop).elim (P.arc_ok z) (hV z))) (fun z ↦ a z - c z) (by
      intro x
      rw [hdeg Prod.fst, hdeg Prod.snd, P.sum_fst, P.sum_snd, Q.sum_fst, Q.sum_snd, hv₁, hv₂])
  let T := Fin m ⊕ Unit
  let B : T → OrderedCycle R := Sum.elim A (fun _ ↦ Q)
  have hn (x : Fin n) :
      (∑ z : X, if (z : Fin n × Fin n).1 = x then c z else 0) ≤
        ∑ z : X, if (z : Fin n × Fin n).1 = x then a z else 0 := by
    apply sum_le_sum
    intro z _
    split
    · exact hle z
    · exact le_rfl
  have hcounts (x : Fin n) : (∑ l : T, if x ∈ (B l).support then (1 : ℕ) else 0) =
      if x ∈ P.support then 2 else 0 := by
    have ht (U : Finset (Fin n × Fin n)) (hU : U ⊆ X) :
        (∑ z : X, if (z : Fin n × Fin n).1 = x then (if (z : Fin n × Fin n) ∈ U then (1 : ℕ) else 0) else 0) =
          ∑ z ∈ U, if z.1 = x then (1 : ℕ) else 0 := by
      rw [← countSub U hU (fun z ↦ if z.1 = x then 1 else 0)]
      apply sum_congr rfl
      intro z _
      split <;> split <;> simp_all
    have hn' : (if x ∈ Q.support then (1 : ℕ) else 0) ≤
        (if x ∈ P.support then (1 : ℕ) else 0) + (if x ∈ P.support then 1 else 0) := by
      have he (z : X) : (if (z : Fin n × Fin n).1 = x then a z else 0) =
        (if (z : Fin n × Fin n).1 = x then (if (z : Fin n × Fin n) ∈ P.arcs then 1 else 0) else 0) +
        (if (z : Fin n × Fin n).1 = x then (if (z : Fin n × Fin n) ∈ V then 1 else 0) else 0) := by
        unfold a
        split <;> simp_all
      have hn := hn x
      unfold c at hn
      simp_rw [he] at hn
      rw [sum_add_distrib, ht _ hQsub, ht _ subset_union_left, ht _ subset_union_right,
        Q.sum_fst, P.sum_fst, hv₁] at hn
      exact hn
    rw [Fintype.sum_sum_type]
    change (∑ l, if x ∈ (A l).support then (1 : ℕ) else 0) +
      (∑ _ : Unit, if x ∈ Q.support then (1 : ℕ) else 0) = _
    rw [hA x, hdeg Prod.fst, Q.sum_fst, P.sum_fst, hv₁]
    simp only [univ_unique, sum_singleton]
    rw [tsub_add_cancel_of_le hn']
    by_cases hx : x ∈ P.support <;> simp [hx]
  have hsub (l : T) : (B l).support ⊆ P.support := by
    intro x hx
    have hle' := single_le_sum (f := fun l : T ↦ if x ∈ (B l).support then (1 : ℕ) else 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ l)
    rw [hcounts, if_pos hx] at hle'
    by_contra h
    simp [h] at hle'
  have hlen (l : T) : (B l).len ≤ P.len := by
    simpa only [OrderedCycle.card_support] using card_le_card (hsub l)
  by_cases hfull : ∃ l : T, (B l).len = P.len
  · obtain ⟨l₀, hl₀⟩ := hfull
    have hPfull : (B l₀).support = P.support :=
      eq_of_subset_of_card_le (hsub l₀) (by simp [OrderedCycle.card_support, hl₀])
    let U := (univ : Finset T).erase l₀
    have hcount' (x : Fin n) : (∑ l ∈ U, if x ∈ (B l).support then (1 : ℕ) else 0) =
      if x ∈ P.support then 1 else 0 := by
      have hh := sum_erase_add (s := (univ : Finset T)) (f := fun l ↦ if x ∈ (B l).support then (1 : ℕ) else 0) (mem_univ l₀)
      rw [hcounts, hPfull] at hh
      change (∑ l ∈ U, if x ∈ (B l).support then (1 : ℕ) else 0) + _ = _ at hh
      by_cases hx : x ∈ P.support <;> simp only [hx, if_true, if_false, Nat.add_zero] at hh ⊢ <;> omega
    have hother (l : U) : (B l).len < P.len := by
      refine lt_of_le_of_ne (hlen l) ?_
      intro h
      have hu : (B l).support = P.support :=
        eq_of_subset_of_card_le (hsub l) (by simp [OrderedCycle.card_support, h])
      let j : T := Sum.inr ()
      have hj0 : j ≠ l₀ := by
        intro he
        have hh : (B j).len < P.len := hQ
        rw [he, hl₀] at hh
        exact (Nat.lt_irrefl _) hh
      have hjl : j ≠ (l : T) := by
        intro he
        have hh : (B j).len < P.len := hQ
        rw [he, h] at hh
        exact (Nat.lt_irrefl _) hh
      let x := Q.v ⟨0, Q.pos⟩
      have hx : x ∈ (B j).support := (Q.mem_support _).mpr ⟨_, rfl⟩
      have hxP := hsub j hx
      have hj : j ∈ U := by simp [U, hj0]
      have hh : (∑ z ∈ U.erase j, if x ∈ (B z).support then (1 : ℕ) else 0) + 1 = 1 := by
        simpa only [hx, if_true, hcount', hxP] using
          sum_erase_add (s := U) (f := fun z ↦ if x ∈ (B z).support then (1 : ℕ) else 0) hj
      have hl := single_le_sum (f := fun z : T ↦ if x ∈ (B z).support then (1 : ℕ) else 0)
        (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hjl.symm, l.prop⟩)
      rw [hu, if_pos hxP] at hl
      omega
    let e : Fin (Fintype.card (Bool × U)) ≃ Bool × U := (Fintype.equivFin _).symm
    refine ⟨_, fun j ↦ B (e j).2, fun j ↦ ⟨hother _, hsub _⟩, fun x ↦ ?_⟩
    rw [e.sum_comp (fun j ↦ if x ∈ (B j.2).support then (1 : ℕ) else 0), Fintype.sum_prod_type]
    simp only [← sum_subtype U (fun _ ↦ Iff.rfl) (fun z ↦ if x ∈ (B z).support then (1 : ℕ) else 0),
      hcount', sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    split <;> simp
  · let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
    refine ⟨_, B ∘ e, fun j ↦ ⟨lt_of_le_of_ne (hlen _) (fun h ↦ hfull ⟨_,h⟩), hsub _⟩, fun x ↦ ?_⟩
    change (∑ j, if x ∈ (B (e j)).support then (1 : ℕ) else 0) = _
    rw [e.sum_comp (fun j ↦ if x ∈ (B j).support then (1 : ℕ) else 0), hcounts]

private def CertifiedCycle {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) : Prop :=
  (∃! E, PerfectMatching M₁ I (I ∩ P.support) (P.support \ I) E) ∧
  (∃! E, PerfectMatching M₂ I (I ∩ P.support) (P.support \ I) E)

private theorem coverFromMatchings {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E₁ E₂ : Finset (Fin n × Fin n)} (h₁ : PerfectMatching M₁ I L R E₁)
    (h₂ : PerfectMatching M₂ I L R E₂) :
    ∃ m, ∃ P : Fin m → OrderedCycle (TwoArc M₁ M₂ I),
      ∀ x, (∑ i, if x ∈ (P i).support then (1 : ℕ) else 0) =
        (if x ∈ L then 1 else 0) + (if x ∈ R then 1 else 0) := by
  classical
  let g : E₁ ⊕ E₂ → Fin n × Fin n := Sum.elim Subtype.val fun z ↦ ((z : Fin n × Fin n).2, (z : Fin n × Fin n).1)
  have hg (z : E₁ ⊕ E₂) : TwoArc M₁ M₂ I (g z).1 (g z).2 := by
    rcases z with z | z
    · exact Or.inl (h₁.1 z z.prop).2.2
    · exact Or.inr (h₂.1 z z.prop).2.2
  have hloop (z : E₁ ⊕ E₂) : (g z).1 ≠ (g z).2 := by
    intro he
    rcases hg z with h | h
    · exact h.2.1 (he ▸ h.1)
    · exact h.2.1 (he.symm ▸ h.1)
  have hp (x : Fin n) : (∑ z, if (g z).1 = x then (1 : ℕ) else 0) =
        (if x ∈ L then 1 else 0) + (if x ∈ R then 1 else 0) := by
    rw [Fintype.sum_sum_type]
    change (∑ z : E₁, if (z : Fin n × Fin n).1 = x then (1 : ℕ) else 0) +
      (∑ z : E₂, if (z : Fin n × Fin n).2 = x then (1 : ℕ) else 0) = _
    rw [← sum_subtype E₁ (fun _ ↦ Iff.rfl) (fun z ↦ if z.1 = x then (1 : ℕ) else 0),
      ← sum_subtype E₂ (fun _ ↦ Iff.rfl) (fun z ↦ if z.2 = x then (1 : ℕ) else 0),
      match_sum_fst h₁, match_sum_snd h₂]
  have hq (x : Fin n) : (∑ z, if (g z).2 = x then (1 : ℕ) else 0) =
        (if x ∈ R then 1 else 0) + (if x ∈ L then 1 else 0) := by
    rw [Fintype.sum_sum_type]
    change (∑ z : E₁, if (z : Fin n × Fin n).2 = x then (1 : ℕ) else 0) +
      (∑ z : E₂, if (z : Fin n × Fin n).1 = x then (1 : ℕ) else 0) = _
    rw [← sum_subtype E₁ (fun _ ↦ Iff.rfl) (fun z ↦ if z.2 = x then (1 : ℕ) else 0),
      ← sum_subtype E₂ (fun _ ↦ Iff.rfl) (fun z ↦ if z.1 = x then (1 : ℕ) else 0),
      match_sum_snd h₁, match_sum_fst h₂]
  obtain ⟨m, P, hP⟩ := cycleDecompose g hg hloop (fun _ ↦ 1) (fun x ↦ by rw [hp, hq, add_comm])
  exact ⟨m, P, fun x ↦ (hP x).trans (hp x)⟩

set_option maxHeartbeats 800000 in
private theorem reducibleCycle {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (hn : ¬ CertifiedCycle P) :
    ∃ m, ∃ B : Fin m → OrderedCycle (TwoArc M₁ M₂ I),
      (∀ l, (B l).len < P.len ∧ (B l).support ⊆ P.support) ∧
      ∀ x, (∑ l, if x ∈ (B l).support then (1 : ℕ) else 0) = if x ∈ P.support then 2 else 0 := by
  classical
  let L := I ∩ P.support
  let R := P.support \ I
  let F₁ := (univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v (finRotate P.len i)))
  let F₂ := (univ.filter (fun i ↦ P.v i ∈ I)).image (fun i ↦ (P.v i, P.v ((finRotate P.len).symm i)))
  have hm₁ : PerfectMatching M₁ I L R F₁ := cyclePerfect₁ P
  have hm₂ : PerfectMatching M₂ I L R F₂ := cyclePerfect₂ P
  have alt : (∃ E, PerfectMatching M₁ I L R E ∧ ¬ E ⊆ F₁) ∨
      (∃ E, PerfectMatching M₂ I L R E ∧ ¬ E ⊆ F₂) := by
    by_contra! hh
    exact hn ⟨⟨F₁, hm₁, fun E hE ↦ matching_eq_of_subset hm₁ hE (hh.1 E hE)⟩,
      ⟨F₂, hm₂, fun E hE ↦ matching_eq_of_subset hm₂ hE (hh.2 E hE)⟩⟩
  have doSplit {E₁ E₂ : Finset (Fin n × Fin n)}
      (h₁ : PerfectMatching M₁ I L R E₁) (h₂ : PerfectMatching M₂ I L R E₂)
      (i j : Fin P.len) (hij : j ≠ finRotate P.len i)
      (he : (P.v i, P.v j) ∈ E₁ ∨ (P.v j, P.v i) ∈ E₂) :
      ∃ m, ∃ B : Fin m → OrderedCycle (TwoArc M₁ M₂ I),
        (∀ l, (B l).len < P.len ∧ (B l).support ⊆ P.support) ∧
        ∀ x, (∑ l, if x ∈ (B l).support then (1 : ℕ) else 0) = if x ∈ P.support then 2 else 0 := by
    let rev : (Fin n × Fin n) ↪ (Fin n × Fin n) := (Equiv.prodComm _ _).toEmbedding
    let V := E₁ ∪ E₂.map rev
    have hd : Disjoint E₁ (E₂.map rev) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hz'
      exact (h₂.1 a ha).2.2.2.1 (h₁.1 _ hz).2.2.1
    have hV (z : Fin n × Fin n) (hz : z ∈ V) : TwoArc M₁ M₂ I z.1 z.2 := by
      rcases mem_union.mp hz with h | h
      · exact Or.inl (h₁.1 z h).2.2
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
        exact Or.inr (h₂.1 a ha).2.2
    have hloop (x y : Fin n) (h : TwoArc M₁ M₂ I x y) : x ≠ y := by
      rintro rfl
      rcases h with h | h <;> exact h.2.1 h.1
    have hsplit (x : Fin n) : ((if x ∈ L then 1 else 0) + (if x ∈ R then 1 else 0) : ℕ) =
          if x ∈ P.support then 1 else 0 := by
      by_cases hi : x ∈ I <;> by_cases hs : x ∈ P.support <;> simp [L, R, hi, hs]
    have hF (x : Fin n) : (∑ z ∈ V, if z.1 = x then (1 : ℕ) else 0) =
        if x ∈ P.support then 1 else 0 := by
      dsimp only [V]
      rw [sum_union hd, sum_map]
      change (∑ z ∈ E₁, if z.1 = x then (1 : ℕ) else 0) +
        (∑ z ∈ E₂, if z.2 = x then (1 : ℕ) else 0) = _
      rw [match_sum_fst h₁, match_sum_snd h₂, hsplit]
    have hS (x : Fin n) : (∑ z ∈ V, if z.2 = x then (1 : ℕ) else 0) =
        if x ∈ P.support then 1 else 0 := by
      dsimp only [V]
      rw [sum_union hd, sum_map]
      change (∑ z ∈ E₁, if z.2 = x then (1 : ℕ) else 0) +
        (∑ z ∈ E₂, if z.1 = x then (1 : ℕ) else 0) = _
      rw [match_sum_snd h₁, match_sum_fst h₂, add_comm, hsplit]
    apply cycleSubdivide P V hV hloop hF hS i j hij
    exact he.elim (mem_union_left _) (fun h ↦ mem_union_right _ (mem_map.mpr ⟨_, h, rfl⟩))
  rcases alt with ⟨E, h, hn'⟩ | ⟨E, h, hn'⟩
  · obtain ⟨⟨x,y⟩, he, hne⟩ := not_subset.mp hn'
    obtain ⟨i, rfl⟩ := (P.mem_support _).mp (mem_inter.mp (h.1 _ he).1).2
    obtain ⟨j, rfl⟩ := (P.mem_support _).mp (mem_sdiff.mp (h.1 _ he).2.1).1
    apply doSplit h hm₂ i j _ (Or.inl he)
    rintro rfl
    exact hne (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (h.1 _ he).2.2.1⟩, rfl⟩)
  · obtain ⟨⟨y,x⟩, he, hne⟩ := not_subset.mp hn'
    obtain ⟨j, rfl⟩ := (P.mem_support _).mp (mem_inter.mp (h.1 _ he).1).2
    obtain ⟨i, rfl⟩ := (P.mem_support _).mp (mem_sdiff.mp (h.1 _ he).2.1).1
    apply doSplit hm₁ h i j _ (Or.inr he)
    rintro rfl
    exact hne (mem_image.mpr ⟨finRotate P.len i, mem_filter.mpr ⟨mem_univ _, (h.1 _ he).2.2.1⟩, by simp only [Equiv.symm_apply_apply]⟩)

private theorem refineCycle {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)} (b : ℕ) :
    ∀ (P : OrderedCycle (TwoArc M₁ M₂ I)), P.len ≤ b →
    ∃ m, ∃ A : Fin m → OrderedCycle (TwoArc M₁ M₂ I),
      (∀ j, CertifiedCycle (A j) ∧ (A j).support ⊆ P.support) ∧
      ∀ x, (∑ j, if x ∈ (A j).support then (1 : ℕ) else 0) = if x ∈ P.support then 2 ^ b else 0 := by
  classical
  induction b with
  | zero => intro P h; exact (by have := P.pos; omega : False).elim
  | succ b ih =>
    intro P hlen
    by_cases h : CertifiedCycle P
    · refine ⟨2 ^ (b+1), fun _ ↦ P, fun _ ↦ ⟨h, le_rfl⟩, fun x ↦ ?_⟩
      by_cases hx : x ∈ P.support <;> simp [hx]
    · obtain ⟨l, B, hB, hBc⟩ := reducibleCycle P h
      choose m A hA hAc using fun j ↦ ih (B j) (by have := (hB j).1; omega)
      let T := Σ j : Fin l, Fin (m j)
      let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
      refine ⟨_, fun i ↦ A (e i).1 (e i).2, fun i ↦
        ⟨(hA _ _).1, (hA _ _).2.trans (hB (e i).1).2⟩, fun x ↦ ?_⟩
      let g (j : Fin l) (i : Fin (m j)) : ℕ := if x ∈ (A j i).support then 1 else 0
      change (∑ i, g (e i).1 (e i).2) = _
      rw [e.sum_comp (fun i ↦ g i.1 i.2), Fintype.sum_sigma' g]
      change (∑ j, ∑ i, if x ∈ (A j i).support then (1 : ℕ) else 0) = _
      simp_rw [hAc]
      have hh : (∑ j, if x ∈ (B j).support then (2 ^ b : ℕ) else 0) =
          2 ^ b * (∑ j, if x ∈ (B j).support then (1 : ℕ) else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp_all
      rw [hh, hBc, pow_succ]
      split <;> simp_all

private theorem certifiedCover {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (I J : Finset (Fin n))
    (hI₁ : M₁.Indep (↑I : Set (Fin n))) (hI₂ : M₂.Indep (↑I : Set (Fin n)))
    (hJ₁ : M₁.Indep (↑J : Set (Fin n))) (hJ₂ : M₂.Indep (↑J : Set (Fin n)))
    (hcard : I.card = J.card) :
    ∃ m, ∃ A : Fin m → OrderedCycle (TwoArc M₁ M₂ I),
      (∀ j, CertifiedCycle (A j) ∧ (A j).support ⊆ (I \ J) ∪ (J \ I)) ∧
      ∀ x, (∑ j, if x ∈ (A j).support then (1 : ℕ) else 0) =
        if x ∈ (I \ J) ∪ (J \ I) then 2 ^ n else 0 := by
  classical
  obtain ⟨E₁, h₁⟩ := perfectMatchingOfIndep M₁ I J hI₁ hJ₁ hcard
  obtain ⟨E₂, h₂⟩ := perfectMatchingOfIndep M₂ I J hI₂ hJ₂ hcard
  obtain ⟨l, P, hP⟩ := coverFromMatchings h₁ h₂
  have hl (j : Fin l) : (P j).len ≤ n := by
    simpa [OrderedCycle.card_support] using card_le_univ (P j).support
  have hP' (x : Fin n) : (∑ j, if x ∈ (P j).support then (1 : ℕ) else 0) =
      if x ∈ (I \ J) ∪ (J \ I) then 1 else 0 := by
    rw [hP]
    by_cases hI' : x ∈ I <;> by_cases hJ' : x ∈ J <;> simp [hI', hJ']
  have hsub (j : Fin l) : (P j).support ⊆ (I \ J) ∪ (J \ I) := by
    intro x hx
    have h := single_le_sum (f := fun j ↦ if x ∈ (P j).support then (1 : ℕ) else 0)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    rw [if_pos hx, hP'] at h
    by_contra hn
    simp [hn] at h
  choose m A hA hAc using fun j ↦ refineCycle n (P j) (hl j)
  let T := Σ j : Fin l, Fin (m j)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨_, fun i ↦ A (e i).1 (e i).2, fun i ↦ ⟨(hA _ _).1, (hA _ _).2.trans (hsub _)⟩, fun x ↦ ?_⟩
  let g (j : Fin l) (i : Fin (m j)) : ℕ := if x ∈ (A j i).support then 1 else 0
  change (∑ i, g (e i).1 (e i).2) = _
  rw [e.sum_comp (fun i ↦ g i.1 i.2), Fintype.sum_sigma' g]
  change (∑ j, ∑ i, if x ∈ (A j i).support then (1 : ℕ) else 0) = _
  simp_rw [hAc]
  have hh : (∑ j, if x ∈ (P j).support then (2 ^ n : ℕ) else 0) =
      2 ^ n * (∑ j, if x ∈ (P j).support then (1 : ℕ) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp_all
  rw [hh, hP']
  split <;> simp_all

private theorem uniqueSubmatching {n : ℕ} {M : Matroid (Fin n)} {I L R l r : Finset (Fin n)}
    {E F : Finset (Fin n × Fin n)} (hE : PerfectMatching M I L R E)
    (hunique : ∃! E, PerfectMatching M I L R E) (hF : PerfectMatching M I l r F)
    (hsub : F ⊆ E) (hl : l ⊆ L) (hr : r ⊆ R) : ∃! F, PerfectMatching M I l r F := by
  classical
  have hrem₁ (e : Fin n × Fin n) (he : e ∈ E \ F) : e.1 ∉ l := by
    intro hx
    obtain ⟨b, hb, _⟩ := match_mem_left hF hx
    obtain ⟨c, _, hc⟩ := match_mem_left hE (hl hx)
    have h := (hc _ (hsub hb)).trans (hc _ (Prod.eta e ▸ (mem_sdiff.mp he).1)).symm
    exact (mem_sdiff.mp he).2 (by simpa [h] using hb)
  have hrem₂ (e : Fin n × Fin n) (he : e ∈ E \ F) : e.2 ∉ r := by
    intro hx
    obtain ⟨b, hb, _⟩ := match_mem_right hF hx
    obtain ⟨c, _, hc⟩ := match_mem_right hE (hr hx)
    have h := (hc _ (hsub hb)).trans (hc _ (Prod.eta e ▸ (mem_sdiff.mp he).1)).symm
    exact (mem_sdiff.mp he).2 (by simpa [h] using hb)
  refine ⟨F, hF, fun G hG ↦ ?_⟩
  let H := (E \ F) ∪ G
  have hH : PerfectMatching M I L R H := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with he | he
      · exact hE.1 e (mem_sdiff.mp he).1
      · exact ⟨hl (hG.1 e he).1, hr (hG.1 e he).2.1, (hG.1 e he).2.2⟩
    · intro x hx
      by_cases hxl : x ∈ l
      · obtain ⟨y, hy, huniq⟩ := match_mem_left hG hxl
        refine ⟨y, mem_union_right _ hy, fun z hz ↦ ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact (hrem₁ _ hz hxl).elim
        · exact huniq z hz
      · obtain ⟨y, hy, huniq⟩ := match_mem_left hE hx
        refine ⟨y, mem_union_left _ (mem_sdiff.mpr ⟨hy, fun he ↦ hxl (hF.1 _ he).1⟩), fun z hz ↦ ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact huniq z (mem_sdiff.mp hz).1
        · exact (hxl (hG.1 _ hz).1).elim
    · intro y hy
      by_cases hyr : y ∈ r
      · obtain ⟨x, hx, huniq⟩ := match_mem_right hG hyr
        refine ⟨x, mem_union_right _ hx, fun z hz ↦ ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact (hrem₂ _ hz hyr).elim
        · exact huniq z hz
      · obtain ⟨x, hx, huniq⟩ := match_mem_right hE hy
        refine ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx, fun he ↦ hyr (hF.1 _ he).2.1⟩), fun z hz ↦ ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact huniq z (mem_sdiff.mp hz).1
        · exact (hyr (hG.1 _ hz).2.1).elim
  obtain ⟨P, hP, hh⟩ := hunique
  have heq : H = E := (hh _ hH).trans (hh _ hE).symm
  apply matching_eq_of_subset hF hG
  intro e he
  have hm : e ∈ E := heq ▸ (mem_union_right (E \ F) he : e ∈ H)
  by_contra hn
  exact hrem₁ e (mem_sdiff.mpr ⟨hm, hn⟩) (hG.1 e he).1

private theorem matched_cards {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    {E : Finset (Fin n × Fin n)} (h : PerfectMatching M I L R E) : L.card = R.card := by
  classical
  have hsrc : (∑ x : Fin n, ∑ z ∈ E, if z.1 = x then (1 : ℕ) else 0) = E.card := by
    rw [sum_comm]
    simp
  have hdst : (∑ x : Fin n, ∑ z ∈ E, if z.2 = x then (1 : ℕ) else 0) = E.card := by
    rw [sum_comm]
    simp
  rw [← hsrc] at hdst
  simp_rw [match_sum_fst h, match_sum_snd h, ← card_filter] at hdst
  simpa using hdst.symm

private theorem uniqueExchange {n : ℕ} {M : Matroid (Fin n)} {I L R : Finset (Fin n)}
    (hE : M.E = Set.univ) (hI : M.Indep (↑I : Set (Fin n)))
    (hl : L ⊆ I) (hr : Disjoint I R) (h : ∃! E, PerfectMatching M I L R E) :
    M.Indep (↑((I \ L) ∪ R) : Set (Fin n)) := by
  classical
  have hcard := matched_cards h.exists.choose_spec
  let J := (I \ L) ∪ R
  have hIL : I \ J = L := by
    ext x
    have h1 : x ∈ L → x ∈ I := fun h ↦ hl h
    have h2 : x ∈ I → x ∈ R → False := fun hi hr' ↦ Finset.disjoint_left.mp hr hi hr'
    simp only [J, mem_sdiff, mem_union]; tauto
  have hJR : J \ I = R := by
    ext x
    have h2 : x ∈ I → x ∈ R → False := fun hi hr' ↦ Finset.disjoint_left.mp hr hi hr'
    simp only [J, mem_sdiff, mem_union]; tauto
  have hcard' : I.card = J.card := by
    have hdis : Disjoint (I \ L) R := hr.mono_left Finset.sdiff_subset
    have hh := card_sdiff_add_card_inter I L
    rw [inter_eq_right.mpr hl] at hh
    rw [show J.card = (I \ L).card + R.card from card_union_of_disjoint hdis]
    omega
  apply lemma_2_2 M hE I J hI hcard'
  rwa [hIL, hJR]

private theorem OrderedCycle.offset_add_left {n : ℕ} {R : Fin n → Fin n → Prop}
    (P : OrderedCycle R) (j : ℕ) : Function.Bijective (fun s : Fin P.len ↦ P.offset s j) := by
  have : NeZero P.len := ⟨Nat.ne_of_gt P.pos⟩
  have he : ∀ s, P.offset s j = s + ⟨j % P.len, Nat.mod_lt _ P.pos⟩ := by
    intro s
    apply Fin.ext
    exact (Nat.add_mod_mod _ _ _).symm
  simp_rw [he]
  exact (Equiv.addRight (⟨j % P.len, Nat.mod_lt _ P.pos⟩ : Fin P.len)).bijective

private theorem window_alt {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (s : Fin P.len) (t : ℕ) :
    (P.v (P.offset s (2*t)) ∈ I ↔ P.v s ∈ I) ∧
    (P.v (P.offset s (2*t+1)) ∈ I ↔ P.v s ∉ I) := by
  induction t with
  | zero =>
    simp only [mul_zero, P.offset_zero, iff_self, true_and]
    rw [P.offset_succ, P.offset_zero]
    exact cycle_alt P s
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega, P.offset_succ s (2*t+1)]
    have hn := cycle_alt P (P.offset s (2*t+1))
    have he : P.v (P.offset s (2*(t+1))) ∈ I ↔ P.v s ∈ I := by
      rw [show 2*(t+1) = 2*t+1+1 by omega, P.offset_succ s (2*t+1), hn]
      tauto
    exact ⟨by rw [hn]; tauto, by rw [P.offset_succ, cycle_alt, show 2*t+1+1 = 2*(t+1) by omega, he]⟩

private def windowSide {n : ℕ} {R : Fin n → Fin n → Prop} (P : OrderedCycle R)
    (s : Fin P.len) (t phase : ℕ) : Finset (Fin n) :=
  (range t).image (fun i ↦ P.v (P.offset s (2*i + phase)))

set_option maxHeartbeats 600000 in
private theorem windowMatching {n p : ℕ} {M : Matroid (Fin n)} {I : Finset (Fin n)}
    {R : Fin n → Fin n → Prop} (P : OrderedCycle R) (s : Fin P.len)
    (hbound : 2*p < P.len) (phase : ℕ) (hphase : phase ≤ 1)
    (q : Equiv.Perm (Fin P.len))
    (hstep : ∀ i < p, q (P.offset s (2*i+2*phase)) = P.offset s (2*i+1))
    (hflip : ∀ i, P.v (q i) ∈ I ↔ P.v i ∉ I)
    (hswap : ∀ i, P.v i ∈ I → ExchangeArc M I (P.v i) (P.v (q i)))
    (hI : ∀ i < p, P.v (P.offset s (2*i+2*phase)) ∈ I)
    (hunique : ∃! E, PerfectMatching M I (I ∩ P.support) (P.support \ I) E) :
    ∃! E, PerfectMatching M I (windowSide P (P.offset s (2*phase)) p 0) (windowSide P s p 1) E := by
  classical
  have hOff (a b : ℕ) : P.offset (P.offset s a) b = P.offset s (b+a) := by
    apply Fin.ext
    simp only [OrderedCycle.offset, Nat.mod_add_mod]
    congr 1
    omega
  let u : Fin p ↪ Fin n := ⟨fun i ↦ P.v (P.offset s (2*i.val+2*phase)), fun i j h ↦ by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hh := P.offset_injective s (by omega : 2*i.val+2*phase < P.len)
      (by omega : 2*j.val+2*phase < P.len) (P.v.injective h)
    omega⟩
  let v : Fin p ↪ Fin n := ⟨fun i ↦ P.v (P.offset s (2*i.val+1)), fun i j h ↦ by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hh := P.offset_injective s (by omega : 2*i.val+1 < P.len)
      (by omega : 2*j.val+1 < P.len) (P.v.injective h)
    omega⟩
  have hu : univ.map u = windowSide P (P.offset s (2*phase)) p 0 := by
    ext x
    simp only [mem_map, mem_univ, true_and, windowSide, mem_image, mem_range, Nat.add_zero, hOff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
  have hv : univ.map v = windowSide P s p 1 := by
    ext x
    simp only [mem_map, mem_univ, true_and, windowSide, mem_image, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
  rw [← hu, ← hv]
  apply uniqueSubmatching (cyclePerfect P q hflip hswap) hunique
  · apply perfectOfEmbeddings
    intro i
    change ExchangeArc M I (P.v (P.offset s (2*i.val+2*phase))) (P.v (P.offset s (2*i.val+1)))
    rw [← hstep i.val i.isLt]
    exact hswap _ (hI i.val i.isLt)
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨P.offset s (2*i.val+2*phase), mem_filter.mpr ⟨mem_univ _, hI i.val i.isLt⟩,
      by rw [hstep i.val i.isLt]; rfl⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨hI i.val i.isLt, (P.mem_support _).mpr ⟨_,rfl⟩⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    refine mem_sdiff.mpr ⟨(P.mem_support _).mpr ⟨_,rfl⟩, ?_⟩
    change P.v (P.offset s (2*i.val+1)) ∉ I
    rw [← hstep i.val i.isLt]
    exact (hswap _ (hI i.val i.isLt)).2.1

private theorem windowFeasible {n p : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ)
    (hI₁ : M₁.Indep (↑I : Set (Fin n))) (hI₂ : M₂.Indep (↑I : Set (Fin n)))
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (hP : CertifiedCycle P) (s : Fin P.len)
    (hs : P.v s ∈ I) (hb : 2*p < P.len) :
    M₁.Indep (↑((I \ windowSide P s (p+1) 0) ∪ windowSide P s p 1) : Set (Fin n)) ∧
    M₂.Indep (↑((I \ windowSide P s (p+1) 0) ∪ windowSide P s p 1) : Set (Fin n)) := by
  classical
  have ha (i : ℕ) : P.v (P.offset s (2*i)) ∈ I := ((window_alt P s i).1).mpr hs
  have hd : Disjoint I (windowSide P s p 1) := by
    rw [Finset.disjoint_left]
    intro x hx hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    exact ((window_alt P s j).2.mp hx) hs
  have hW {u : Finset (Fin n)} (hu : u ⊆ windowSide P s (p+1) 0) : u ⊆ I := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hu hx)
    simpa only [Nat.add_zero] using ha j
  have hr (phase : ℕ) (hphase : phase ≤ 1) :
      windowSide P (P.offset s (2*phase)) p 0 ⊆ windowSide P s (p+1) 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have he : P.offset (P.offset s (2*phase)) (2*i+0) = P.offset s (2*(i+phase)+0) := by
      apply Fin.ext
      simp only [OrderedCycle.offset, Nat.mod_add_mod]
      congr 1
      omega
    exact mem_image.mpr ⟨i+phase, mem_range.mpr (by have := mem_range.mp hi; omega), by rw [he]⟩
  have hsub {l : Finset (Fin n)} (hl : l ⊆ windowSide P s (p+1) 0) :
      (↑((I \ windowSide P s (p+1) 0) ∪ windowSide P s p 1) : Set (Fin n)) ⊆ ↑((I \ l) ∪ windowSide P s p 1) := by
    have hco : (↑l : Set (Fin n)) ⊆ ↑(windowSide P s (p+1) 0) := hl
    simp only [coe_sdiff, coe_union]
    tauto_set
  have h₁ := windowMatching P s hb 0 (by omega) (finRotate P.len)
    (fun i _ ↦ by rw [show 2*i+2*0 = 2*i by omega, P.offset_succ]) (cycle_alt P)
    (fun i hI ↦ (P.edge i).resolve_right (fun h ↦ h.2.1 hI))
    (fun i _ ↦ by simpa only [mul_zero, Nat.add_zero] using ha i) hP.1
  have h₂ := windowMatching P s hb 1 (by omega) (finRotate P.len).symm
    (fun i _ ↦ by rw [show 2*i+2*1 = 2*i+1+1 by omega, P.offset_succ, Equiv.symm_apply_apply])
    (fun i ↦ by have h := cycle_alt P ((finRotate P.len).symm i); simp only [Equiv.apply_symm_apply] at h; tauto)
    (fun i hI ↦ by
      have h := P.edge ((finRotate P.len).symm i)
      rw [Equiv.apply_symm_apply] at h
      exact h.resolve_left (fun h' ↦ h'.2.1 hI))
    (fun i _ ↦ by simpa only [Nat.mul_succ, Nat.mul_one] using ha (i+1)) hP.2
  exact ⟨(uniqueExchange hE₁ hI₁ (hW (hr 0 (by omega))) hd h₁).subset (hsub (hr 0 (by omega))),
    (uniqueExchange hE₂ hI₂ (hW (hr 1 (by omega))) hd h₂).subset (hsub (hr 1 (by omega)))⟩

private theorem windowCount {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (t phase : ℕ) (hphase : phase ≤ 1)
    (hbound : ∀ i < t, 2*i+phase < P.len) (x : Fin n) :
    (∑ s ∈ univ.filter (fun s ↦ P.v s ∈ I), if x ∈ windowSide P s t phase then (1 : ℕ) else 0) =
      if x ∈ P.support ∧ (x ∈ I ↔ phase = 0) then t else 0 := by
  classical
  have hi (s : Fin P.len) : Set.InjOn (fun i : ℕ ↦ P.v (P.offset s (2*i+phase))) (↑(range t)) := by
    intro a ha b hb h
    have he := P.offset_injective s (hbound a (mem_range.mp ha)) (hbound b (mem_range.mp hb)) (P.v.injective h)
    omega
  have hsum (s : Fin P.len) : (if x ∈ windowSide P s t phase then (1 : ℕ) else 0) =
      ∑ i ∈ range t, if P.v (P.offset s (2*i+phase)) = x then 1 else 0 := by
    have h := sum_image (s := range t) (f := fun y ↦ if y = x then (1 : ℕ) else 0) (hi s)
    rw [← h]
    change (if x ∈ windowSide P s t phase then (1 : ℕ) else 0) =
      ∑ y ∈ windowSide P s t phase, if y = x then 1 else 0
    by_cases hx : x ∈ windowSide P s t phase
    · rw [if_pos hx, sum_eq_single_of_mem x hx (fun y _ hy ↦ if_neg hy), if_pos rfl]
    · rw [if_neg hx]
      symm
      apply sum_eq_zero
      intro y hy
      exact if_neg (fun (he : y = x) ↦ hx (he ▸ hy))
  simp_rw [hsum]
  rw [sum_comm]
  have hh (i : ℕ) : (∑ s ∈ univ.filter (fun s ↦ P.v s ∈ I),
      if P.v (P.offset s (2*i+phase)) = x then (1 : ℕ) else 0) =
      if x ∈ P.support ∧ (x ∈ I ↔ phase = 0) then 1 else 0 := by
    by_cases hx : x ∈ P.support
    · obtain ⟨j, rfl⟩ := (P.mem_support x).mp hx
      let e := Equiv.ofBijective _ (P.offset_add_left (2*i+phase))
      let s := e.symm j
      have hs : P.offset s (2*i+phase) = j := e.apply_symm_apply j
      have hmem : P.v s ∈ I ↔ (P.v j ∈ I ↔ phase = 0) := by
        have h₀ := (window_alt P s i).1
        have h₁ := (window_alt P s i).2
        obtain hp | hp : phase = 0 ∨ phase = 1 := by omega
        · simp only [hp, Nat.add_zero] at hs
          rw [hs] at h₀
          simpa [hp, iff_comm] using h₀
        · simp only [hp] at hs
          rw [hs] at h₁
          simp [hp]
          tauto
      have hneq (s' : Fin P.len) (hne : s' ≠ s) : P.v (P.offset s' (2*i+phase)) ≠ P.v j := by
        intro he
        apply hne
        exact e.injective ((P.v.injective he).trans hs.symm)
      by_cases hcond : P.v j ∈ I ↔ phase = 0
      · have hsMem : s ∈ univ.filter (fun s ↦ P.v s ∈ I) := mem_filter.mpr ⟨mem_univ _, hmem.mpr hcond⟩
        rw [sum_eq_single_of_mem s hsMem (fun s' _ hn ↦ if_neg (hneq s' hn)), if_pos (congrArg P.v hs),
          if_pos ⟨hx, hcond⟩]
      · rw [if_neg (fun h ↦ hcond h.2)]
        apply sum_eq_zero
        intro s' h'
        exact if_neg (hneq s' (fun he ↦ by
          subst s'
          exact hcond (hmem.mp (mem_filter.mp h').2)))
    · rw [if_neg (fun h ↦ hx h.1)]
      apply sum_eq_zero
      intro s _
      exact if_neg (fun he ↦ hx ((P.mem_support x).mpr ⟨_,he⟩))
  simp_rw [hh]
  by_cases hx : x ∈ P.support ∧ (x ∈ I ↔ phase = 0) <;> simp [hx]

private theorem cycleSmallFamily {n p : ℕ} {M₁ M₂ : Matroid (Fin n)} {I : Finset (Fin n)}
    (hp : 1 ≤ p) (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ)
    (hI₁ : M₁.Indep (↑I : Set (Fin n))) (hI₂ : M₂.Indep (↑I : Set (Fin n)))
    (P : OrderedCycle (TwoArc M₁ M₂ I)) (hP : CertifiedCycle P) :
    ∃ m, ∃ W L : Fin m → Finset (Fin n),
      (∀ i, W i ⊆ P.support \ I ∧ L i ⊆ I ∩ P.support ∧ (W i).card ≤ 2*p ∧ (L i).card ≤ 2*p+1 ∧
        M₁.Indep (↑((I \ L i) ∪ W i) : Set (Fin n)) ∧ M₂.Indep (↑((I \ L i) ∪ W i) : Set (Fin n))) ∧
      (∀ x, (∑ i, if x ∈ W i then (1 : ℕ) else 0) = if x ∈ P.support \ I then p else 0) ∧
      ∀ x, (∑ i, if x ∈ L i then (1 : ℕ) else 0) ≤ if x ∈ I ∩ P.support then p+1 else 0 := by
  classical
  by_cases hlen : P.len ≤ 2*p
  · let w := P.support \ I
    let l := I ∩ P.support
    have hw : w.card ≤ 2*p := (card_le_card Finset.sdiff_subset).trans (P.card_support ▸ hlen)
    have hl : l.card ≤ 2*p+1 := (card_le_card Finset.inter_subset_right).trans (P.card_support ▸ (by omega : P.len ≤ 2*p+1))
    have hd : Disjoint I w := by
      rw [Finset.disjoint_left]
      exact fun x hx hy ↦ (mem_sdiff.mp hy).2 hx
    refine ⟨p, fun _ ↦ w, fun _ ↦ l, fun _ ↦ ⟨Subset.rfl, Subset.rfl, hw, hl,
      uniqueExchange hE₁ hI₁ inter_subset_left hd hP.1,
      uniqueExchange hE₂ hI₂ inter_subset_left hd hP.2⟩, ?_, ?_⟩
    · intro x; by_cases hx : x ∈ w <;> simp only [← show w = P.support \ I from rfl, hx, if_true, if_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, Nat.cast_id]
    · intro x; by_cases hx : x ∈ l <;> simp only [← show l = I ∩ P.support from rfl, hx, if_true, if_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, Nat.cast_id, Nat.le_add_right, Nat.le_refl]
  · have hb : 2*p < P.len := by omega
    let T := univ.filter (fun s : Fin P.len ↦ P.v s ∈ I)
    let e := (Finset.equivFin T).symm
    let W (i : Fin T.card) := windowSide P (e i).val p 1
    let L (i : Fin T.card) := windowSide P (e i).val (p+1) 0
    refine ⟨T.card, W, L, fun i ↦ ?_, ?_, ?_⟩
    · let s := (e i).val
      have hs : P.v s ∈ I := (mem_filter.mp (e i).prop).2
      refine ⟨?_, ?_, ?_, ?_, windowFeasible hE₁ hE₂ hI₁ hI₂ P hP s hs hb⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        exact mem_sdiff.mpr ⟨(P.mem_support _).mpr ⟨_,rfl⟩, fun h ↦ ((window_alt P s j).2.mp h) hs⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx
        refine mem_inter.mpr ⟨?_, (P.mem_support _).mpr ⟨_,rfl⟩⟩
        simpa only [Nat.add_zero] using (window_alt P s j).1.mpr hs
      · exact (card_image_le.trans_eq (card_range _)).trans (by omega)
      · exact (card_image_le.trans_eq (card_range _)).trans (by omega)
    · intro x
      unfold W
      rw [e.sum_comp (fun i : T ↦ if x ∈ windowSide P i.val p 1 then (1 : ℕ) else 0),
        ← sum_subtype T (fun _ ↦ Iff.rfl) (fun i ↦ if x ∈ windowSide P i p 1 then (1 : ℕ) else 0)]
      rw [windowCount P p 1 (by omega) (fun i hi ↦ by omega)]
      simp
    · intro x
      unfold L
      rw [e.sum_comp (fun i : T ↦ if x ∈ windowSide P i.val (p+1) 0 then (1 : ℕ) else 0),
        ← sum_subtype T (fun _ ↦ Iff.rfl) (fun i ↦ if x ∈ windowSide P i (p+1) 0 then (1 : ℕ) else 0)]
      rw [windowCount P (p+1) 0 (by omega) (fun i hi ↦ by omega)]
      simp [and_comm]


private def dropDummies {n : ℕ} (X : Finset (Fin (n + n))) : Finset (Fin n) :=
  univ.filter (fun x ↦ Fin.castAdd n x ∈ X)

private theorem mem_dropDummies {n : ℕ} {X : Finset (Fin (n + n))} {x : Fin n} :
    x ∈ dropDummies X ↔ Fin.castAdd n x ∈ X := by simp [dropDummies]

private theorem card_dropDummies {n : ℕ} (X : Finset (Fin (n + n))) :
    (dropDummies X).card ≤ X.card := by
  let emb : Fin n ↪ Fin (n+n) := ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩
  calc
    _ = ((dropDummies X).map emb).card := (card_map emb).symm
    _ ≤ _ := card_le_card (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_dropDummies.mp hy)

private def padSet {n : ℕ} (S : Finset (Fin n)) (d : ℕ) : Finset (Fin (n + n)) :=
  S.map ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩ ∪
    (univ.filter (fun x : Fin n ↦ x.val < d)).map ⟨Fin.natAdd n, Fin.natAdd_injective n n⟩

private theorem castAdd_mem_padSet {n d : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    Fin.castAdd n x ∈ padSet S d ↔ x ∈ S := by
  simp only [padSet, mem_union, mem_map]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨y, _, e⟩)
    · rwa [← Fin.castAdd_injective n n e] 
    · have e' := congrArg Fin.val e
      simp at e'
      omega
  · exact fun hx ↦ Or.inl ⟨x, hx, rfl⟩

private theorem card_padSet {n d : ℕ} (hd : d ≤ n) (S : Finset (Fin n)) :
    (padSet S d).card = S.card + d := by
  unfold padSet
  rw [card_union_of_disjoint]
  · simp only [card_map]
    congr 1
    rw [card_filter, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < d then (1 : ℕ) else 0),
      ← Finset.card_filter]
    have heq : (range n).filter (fun j ↦ j < d) = range d := by ext j; simp; omega
    rw [heq, card_range]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    obtain ⟨y, _, hy⟩ := mem_map.mp hz'
    have e := congrArg Fin.val hy
    simp at e
    omega

private noncomputable def padMatroid {n : ℕ} (M : Matroid (Fin n)) : Matroid (Fin (n + n)) :=
  (M.sum (freeOn (Set.univ : Set (Fin n)))).mapEquiv finSumFinEquiv

private theorem padMatroid_ground {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    (padMatroid M).E = Set.univ := by
  simp [padMatroid, Matroid.mapEquiv, hE]

private theorem padMatroid_indep {n : ℕ} {M : Matroid (Fin n)} {X : Finset (Fin (n + n))} :
    (padMatroid M).Indep (↑X : Set (Fin (n + n))) ↔ M.Indep (↑(dropDummies X) : Set (Fin n)) := by
  rw [padMatroid, mapEquiv_indep_iff, sum_indep_iff]
  simp only [freeOn_indep_iff, Set.subset_univ, and_true]
  have heq : Sum.inl ⁻¹' (finSumFinEquiv.symm '' (↑X : Set (Fin (n+n)))) =
      (↑(dropDummies X) : Set (Fin n)) := by
    ext x
    change (Sum.inl x ∈ finSumFinEquiv.symm '' (↑X : Set (Fin (n+n)))) ↔ x ∈ dropDummies X
    rw [mem_dropDummies]
    constructor
    · rintro ⟨y, hy, e⟩
      have he : y = Fin.castAdd n x := by simpa using congrArg finSumFinEquiv e
      rwa [← he]
    · intro hx
      exact ⟨Fin.castAdd n x, hx, by simp [finSumFinEquiv_symm_apply_castAdd]⟩
  rw [heq]

private theorem pairFamilyEqual {n p : ℕ} (hp : 1 ≤ p) (M₁ M₂ : Matroid (Fin n))
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) (I J : Finset (Fin n))
    (hI₁ : M₁.Indep (↑I : Set (Fin n))) (hI₂ : M₂.Indep (↑I : Set (Fin n)))
    (hJ₁ : M₁.Indep (↑J : Set (Fin n))) (hJ₂ : M₂.Indep (↑J : Set (Fin n)))
    (hcard : I.card = J.card) :
    ∃ m, ∃ W L : Fin m → Finset (Fin n),
      (∀ i, W i ⊆ J \ I ∧ L i ⊆ I \ J ∧ (W i).card ≤ 2*p ∧ (L i).card ≤ 2*p+1 ∧
        M₁.Indep (↑((I \ L i) ∪ W i) : Set (Fin n)) ∧ M₂.Indep (↑((I \ L i) ∪ W i) : Set (Fin n))) ∧
      (∀ x ∈ J \ I, multiplicity W x = p * 2^n) ∧
      ∀ x ∈ I \ J, multiplicity L x ≤ (p+1) * 2^n := by
  classical
  obtain ⟨l, P, hP, hC⟩ := certifiedCover M₁ M₂ I J hI₁ hI₂ hJ₁ hJ₂ hcard
  choose m W L hwl hw hl using fun j ↦ cycleSmallFamily hp hE₁ hE₂ hI₁ hI₂ (P j) (hP j).1
  let T := Σ j : Fin l, Fin (m j)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let W' (i : Fin (Fintype.card T)) := W (e i).1 (e i).2
  let L' (i : Fin (Fintype.card T)) := L (e i).1 (e i).2
  refine ⟨_, W', L', fun i ↦ ?_, ?_, ?_⟩
  · have hh := hwl (e i).1 (e i).2
    rcases hh with ⟨hW, hL, hCW, hCL, h₁, h₂⟩
    refine ⟨?_, ?_, hCW, hCL, h₁, h₂⟩
    · intro x hx
      have hw' := mem_sdiff.mp (hW hx)
      exact (mem_union.mp ((hP (e i).1).2 hw'.1)).resolve_left (fun hy ↦ hw'.2 (mem_sdiff.mp hy).1)
    · intro x hx
      have hl' := mem_inter.mp (hL hx)
      exact (mem_union.mp ((hP (e i).1).2 hl'.2)).resolve_right (fun hy ↦ (mem_sdiff.mp hy).2 hl'.1)
  · intro x hx
    let g (j : Fin l) (i : Fin (m j)) : ℕ := if x ∈ W j i then 1 else 0
    rw [multiplicity, card_filter]
    change (∑ i, g (e i).1 (e i).2) = _
    rw [e.sum_comp (fun i ↦ g i.1 i.2), Fintype.sum_sigma' g]
    change (∑ j, ∑ i, if x ∈ W j i then (1 : ℕ) else 0) = _
    simp_rw [hw, mem_sdiff, (mem_sdiff.mp hx).2, not_false_eq_true, and_true]
    rw [← show (∑ j, if x ∈ (P j).support then (1 : ℕ) else 0) = 2^n from
      (hC x).trans (if_pos (mem_union_right _ hx)), mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp_all only [mul_zero, mul_one]
  · intro x hx
    let g (j : Fin l) (i : Fin (m j)) : ℕ := if x ∈ L j i then 1 else 0
    rw [multiplicity, card_filter]
    change (∑ i, g (e i).1 (e i).2) ≤ _
    rw [e.sum_comp (fun i ↦ g i.1 i.2), Fintype.sum_sigma' g]
    change (∑ j, ∑ i, if x ∈ L j i then (1 : ℕ) else 0) ≤ _
    refine (sum_le_sum fun j _ ↦ hl j x).trans_eq ?_
    simp_rw [mem_inter, (mem_sdiff.mp hx).1, true_and]
    rw [← show (∑ j, if x ∈ (P j).support then (1 : ℕ) else 0) = 2^n from
      (hC x).trans (if_pos (mem_union_left _ hx)), mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp_all only [mul_zero, mul_one]

private theorem pairFamily {n p : ℕ} (hp : 1 ≤ p) (M₁ M₂ : Matroid (Fin n))
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) (S C : Finset (Fin n))
    (hS₁ : M₁.Indep (↑S : Set (Fin n))) (hS₂ : M₂.Indep (↑S : Set (Fin n)))
    (hC₁ : M₁.Indep (↑C : Set (Fin n))) (hC₂ : M₂.Indep (↑C : Set (Fin n))) :
    ∃ m, ∃ W L : Fin m → Finset (Fin n),
      (∀ i, W i ⊆ C \ S ∧ L i ⊆ S \ C ∧ (W i).card ≤ 2*p ∧ (L i).card ≤ 2*p+1 ∧
        M₁.Indep (↑((S \ L i) ∪ W i) : Set (Fin n)) ∧ M₂.Indep (↑((S \ L i) ∪ W i) : Set (Fin n))) ∧
      (∀ x ∈ C \ S, multiplicity W x = p * 2^(n+n)) ∧
      ∀ x ∈ S \ C, multiplicity L x ≤ (p+1) * 2^(n+n) := by
  classical
  let I := padSet S (C.card - S.card)
  let J := padSet C (S.card - C.card)
  have hI : dropDummies I = S := by ext x; rw [mem_dropDummies, castAdd_mem_padSet]
  have hJ : dropDummies J = C := by ext x; rw [mem_dropDummies, castAdd_mem_padSet]
  have hcard : I.card = J.card := by
    dsimp [I,J]
    rw [card_padSet ((Nat.sub_le _ _).trans (by simpa using card_le_univ C)),
      card_padSet ((Nat.sub_le _ _).trans (by simpa using card_le_univ S))]
    omega
  obtain ⟨m, W, L, hFamily, hW, hL⟩ := pairFamilyEqual hp (padMatroid M₁) (padMatroid M₂)
    (padMatroid_ground M₁ hE₁) (padMatroid_ground M₂ hE₂) I J
    (padMatroid_indep.mpr (hI ▸ hS₁)) (padMatroid_indep.mpr (hI ▸ hS₂))
    (padMatroid_indep.mpr (hJ ▸ hC₁)) (padMatroid_indep.mpr (hJ ▸ hC₂)) hcard
  refine ⟨m, dropDummies ∘ W, dropDummies ∘ L, fun i ↦ ?_, ?_, ?_⟩
  · rcases hFamily i with ⟨hw, hl, hcw, hcl, h₁, h₂⟩
    have heq : dropDummies ((I \ L i) ∪ W i) = (S \ dropDummies (L i)) ∪ dropDummies (W i) := by
      ext x
      have hEq : Fin.castAdd n x ∈ I ↔ x ∈ S := castAdd_mem_padSet
      simp only [mem_dropDummies, mem_union, mem_sdiff, hEq]
    have hW' : dropDummies (W i) ⊆ C \ S := by
      intro x hx
      have h := hw (mem_dropDummies.mp hx)
      simpa only [mem_sdiff, castAdd_mem_padSet, I,J] using h
    have hL' : dropDummies (L i) ⊆ S \ C := by
      intro x hx
      have h := hl (mem_dropDummies.mp hx)
      simpa only [mem_sdiff, castAdd_mem_padSet, I,J] using h
    exact ⟨hW', hL', (card_dropDummies (W i)).trans hcw, (card_dropDummies (L i)).trans hcl,
      heq ▸ padMatroid_indep.mp h₁, heq ▸ padMatroid_indep.mp h₂⟩
  · intro x hx
    have hx' : Fin.castAdd n x ∈ J \ I := by simpa only [mem_sdiff, castAdd_mem_padSet, I,J] using hx
    simpa only [multiplicity, Function.comp_apply, mem_dropDummies] using hW _ hx'
  · intro x hx
    have hx' : Fin.castAdd n x ∈ I \ J := by simpa only [mem_sdiff, castAdd_mem_padSet, I,J] using hx
    simpa only [multiplicity, Function.comp_apply, mem_dropDummies] using hL _ hx'


private theorem deletionValue {n k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (f : Finset (Fin n) → ℝ) (M : Fin k → Matroid (Fin n)) {S : Finset (Fin n)}
    (hS : ExactLocalOptimum f M p S) (x : Fin n) : f (S \ {x}) ≤ f S := by
  apply hS.2
  refine ⟨fun j ↦ (hS.1 j).subset (by simp), ?_, ?_⟩
  · simp [sdiff_eq_empty_iff_subset.mpr Finset.sdiff_subset]
  · apply le_trans (card_le_card (t := {x}) ?_)
    · have h1 : 1 ≤ 2 * k * p := by
        have hpos : 0 < 2 * k * p := by positivity
        omega
      simpa only [card_singleton] using h1
    · intro y hy
      simp only [mem_sdiff, mem_singleton] at hy ⊢
      tauto

private theorem extraExchange {n m q : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (S C : Finset (Fin n)) (hS : M.Indep (↑S : Set (Fin n)))
    (hC : M.Indep (↑C : Set (Fin n))) (W : Fin m → Finset (Fin n))
    (hW : ∀ i, W i ⊆ C \ S) (hcount : ∀ x ∈ C \ S, multiplicity W x ≤ q) :
    ∃ D : Fin m → Finset (Fin n), (∀ i, D i ⊆ S \ C) ∧
      (∀ i, (D i).card ≤ (W i).card) ∧ (∀ x, multiplicity D x ≤ q) ∧
      ∀ i, M.Indep (↑((S \ D i) ∪ W i) : Set (Fin n)) := by
  classical
  let K := S ∩ C
  have hK : M.Indep (↑K : Set (Fin n)) := hS.subset (by simp [K])
  let N := (M ／ (↑K : Set (Fin n))) ↾ (Set.univ : Set (Fin n))
  have nInd (A : Finset (Fin n)) : N.Indep (↑A : Set (Fin n)) ↔
      Disjoint (↑A : Set (Fin n)) (↑K : Set (Fin n)) ∧ M.Indep (↑(A ∪ K) : Set (Fin n)) := by
    simp [N, hK.contract_indep_iff]
  have hCS : (C \ S) ∪ K = C := by ext x; simp [K]; tauto
  have hSC : (S \ C) ∪ K = S := by ext x; simp [K]; tauto
  have nC : N.Indep (↑(C \ S) : Set (Fin n)) := by
    rw [nInd, hCS]; refine ⟨?_, hC⟩
    simp only [Finset.coe_sdiff, K, Finset.coe_inter]
    tauto_set
  have nS : N.Indep (↑(S \ C) : Set (Fin n)) := by
    rw [nInd, hSC]; refine ⟨?_, hS⟩
    simp only [Finset.coe_sdiff, K, Finset.coe_inter]
    tauto_set
  obtain ⟨D₀, hD₀, hcnt, hFeas⟩ := lemma_2_7 N (by simp [N]) (C \ S) (S \ C) nC nS
    m q W hW hcount
  have hb (i : Fin m) : ∃ B : Finset (Fin n), (S \ C) \ D₀ i ⊆ B ∧ B ⊆ S \ C ∧
      (S \ C).card ≤ B.card + (W i).card ∧
      N.Indep (↑(W i ∪ B) : Set (Fin n)) := by
    let X := W i ∪ (S \ C)
    obtain ⟨A, hA, hsub, hfin⟩ := (hFeas i).subset_finite_isBasis_of_subset_of_isRkFinite
      (X := (↑X : Set (Fin n))) (by simp only [coe_union, coe_sdiff, X]; tauto_set)
      (N.isRkFinite_of_finite (Set.toFinite _)) (by simp [N])
    let B := hfin.toFinset \ W i
    have hWsub : W i ⊆ hfin.toFinset := by
      intro x hx
      apply hfin.mem_toFinset.mpr
      apply hsub
      exact Finset.mem_union_left _ hx
    have hAsub : hfin.toFinset ⊆ X := by
      intro x hx
      exact hA.subset (hfin.mem_toFinset.mp hx)
    have hAB : W i ∪ B = hfin.toFinset := by ext x; simp [B]; grind
    have hcard : (S \ C).card ≤ hfin.toFinset.card := by
      have hRank := (N.eRk_mono (a := (↑(S \ C) : Set (Fin n))) (b := (↑X : Set (Fin n)))
        (by simp [X] : (↑(S \ C) : Set (Fin n)) ⊆ ↑X))
      rw [← nS.isBasis_self.encard_eq_eRk, ← hA.encard_eq_eRk,
        ← hfin.coe_toFinset] at hRank
      exact_mod_cast hRank
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr (hsub (Finset.mem_union_right _ hx)), ?_⟩
      exact fun hxW ↦ (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp (hW i hxW)).1
    · intro x hx
      rcases mem_union.mp (hAsub (mem_sdiff.mp hx).1) with hxW | hxS
      · exact False.elim ((mem_sdiff.mp hx).2 hxW)
      · exact hxS
    · have hsum := card_union_le (W i) B
      rw [hAB] at hsum
      omega
    · rw [hAB, hfin.coe_toFinset]
      exact hA.indep
  choose B h₁ h₂ h₃ h₄ using hb
  let D (i : Fin m) := (S \ C) \ B i
  have hDd (i : Fin m) : D i ⊆ D₀ i := by
    intro x hx
    by_contra hx₀
    exact (mem_sdiff.mp hx).2 (h₁ i (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hx₀⟩))
  refine ⟨D, fun _ ↦ Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro i
    dsimp [D]
    rw [Finset.card_sdiff, inter_eq_left.mpr (h₂ i)]
    specialize h₃ i
    omega
  · intro x
    by_cases hx : x ∈ S \ C
    · apply le_trans (Finset.card_le_card (t := univ.filter (fun i ↦ x ∈ D₀ i)) ?_) (hcnt x hx)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, hDd i (mem_filter.mp hi).2⟩
    · have he : univ.filter (fun i ↦ x ∈ D i) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, D]
        exact fun hz ↦ hx (mem_sdiff.mp hz).1
      simp [multiplicity, he]
  · intro i
    have hi := ((nInd _).mp (h₄ i)).2
    have heq : (S \ D i) ∪ W i = (W i ∪ B i) ∪ K := by
      ext x
      have hb' := @h₂ i x
      simp [D, K] at hb' ⊢
      tauto
    rwa [heq]

private theorem countAsSum {ι α : Type*} [Fintype ι] [DecidableEq α]
    (A : ι → Finset α) (x : α) :
    (univ.filter (fun i ↦ x ∈ A i)).card = ∑ i, if x ∈ A i then 1 else 0 :=
  Finset.card_filter _ _

private theorem boundedDeleteSum {n m b : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : NonmonotoneSubmod.Shared.Submodular f) (hf0 : Nonnegative f)
    (S C : Finset (Fin n)) (L : Fin m → Finset (Fin n))
    (hL : ∀ i, L i ⊆ S \ C) (hc : ∀ x ∈ S \ C, multiplicity L x ≤ b)
    (hd : ∀ x, f (S \ {x}) ≤ f S) :
    ∑ i, (f S - f (S \ L i)) ≤ (b : ℝ) * (f S - f (S ∩ C)) := by
  classical
  let ι := Fin m ⊕ (Fin n × Fin b)
  let A : ι → Finset (Fin n) := Sum.elim L fun (x, j) ↦
    if x ∈ S \ C ∧ j.val < b - multiplicity L x then {x} else ∅
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsd : S \ (S ∩ C) = S \ C := by ext x; simp
  have hA (i : ι) : A i ⊆ S \ C := by
    rcases i with i | ⟨x,j⟩
    · exact hL i
    · change (if x ∈ S \ C ∧ j.val < b - multiplicity L x then {x} else ∅) ⊆ S \ C
      split
      · rename_i h
        exact singleton_subset_iff.mpr h.1
      · exact empty_subset _
  have hcount (x : Fin n) (hx : x ∈ S \ C) : multiplicity (A ∘ e) x = b := by
    rw [multiplicity, countAsSum, show (∑ i, if x ∈ (A ∘ e) i then (1 : ℕ) else 0) =
        ∑ i : ι, if x ∈ A i then 1 else 0 from e.sum_comp (fun i : ι ↦ if x ∈ A i then (1 : ℕ) else 0), Fintype.sum_sum_type]
    change (∑ i, if x ∈ L i then (1 : ℕ) else 0) +
      (∑ i : Fin n × Fin b, if x ∈ A (.inr i) then (1 : ℕ) else 0) = b
    rw [← countAsSum L, Fintype.sum_prod_type]
    have hz (y : Fin n) (hy : y ≠ x) : (∑ j : Fin b,
        if x ∈ A (.inr (y, j)) then (1 : ℕ) else 0) = 0 := by
      apply sum_eq_zero
      intro j _
      change (if x ∈ (if y ∈ S \ C ∧ j.val < b - multiplicity L y then {y} else ∅) then 1 else 0) = 0
      split <;> simp [Ne.symm hy]
    rw [sum_eq_single x (fun y _ hy ↦ hz y hy) (by simp)]
    have hsum (j : Fin b) : (if x ∈ A (.inr (x,j)) then (1 : ℕ) else 0) =
        if j.val < b - multiplicity L x then 1 else 0 := by
      change (if x ∈ (if x ∈ S \ C ∧ j.val < b - multiplicity L x then {x} else ∅) then 1 else 0) = _
      simp only [hx, true_and]
      split <;> simp_all
    simp_rw [hsum]
    have hcard : (∑ j : Fin b, if j.val < b - multiplicity L x then (1 : ℕ) else 0)
        = b - multiplicity L x := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < b - multiplicity L x then (1 : ℕ) else 0),
        ← Finset.card_filter]
      have heq : (range b).filter (fun j ↦ j < b - multiplicity L x) =
          range (b - multiplicity L x) := by
        ext j; simp; omega
      rw [heq, card_range]
    rw [hcard]
    exact Nat.add_sub_of_le (hc x hx)
  have ht := lemma_1_2 f hf hf0 S (S ∩ C) inter_subset_left (Fintype.card ι) b
    (A ∘ e) (by rw [hsd]; exact fun i ↦ hA (e i)) (by simpa only [hsd] using hcount)
  have ht' : (∑ i : ι, (f S - f (S \ A i))) ≤ (b : ℝ) * (f S - f (S ∩ C)) := by
    rw [← e.sum_comp (fun i : ι ↦ f S - f (S \ A i))]
    exact ht
  rw [Fintype.sum_sum_type] at ht'
  have hn : 0 ≤ ∑ i : Fin n × Fin b, (f S - f (S \ A (.inr i))) := by
    apply sum_nonneg
    rintro ⟨x,j⟩ _
    change 0 ≤ f S - f (S \ (if x ∈ S \ C ∧ j.val < b - multiplicity L x then {x} else ∅))
    split
    · exact sub_nonneg.mpr (hd x)
    · simp
  exact le_trans (le_add_of_nonneg_right hn) ht'

private theorem exchangeAccounting {n k p m q r : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hr : 0 < r) (hq : q = p * r) (f : Finset (Fin n) → ℝ)
    (hf : NonmonotoneSubmod.Shared.Submodular f) (hf0 : Nonnegative f)
    (M : Fin k → Matroid (Fin n)) (hE : ∀ j, (M j).E = Set.univ) (S C : Finset (Fin n))
    (hC : CommonIndependent M C) (hS : ExactLocalOptimum f M p S)
    (a b : Fin k) (hab : a ≠ b) (W L : Fin m → Finset (Fin n))
    (hW : ∀ i, W i ⊆ C \ S) (hL : ∀ i, L i ⊆ S \ C)
    (hwcard : ∀ i, (W i).card ≤ 2 * p) (hlcard : ∀ i, (L i).card ≤ 2 * p + 1)
    (hwcount : ∀ x ∈ C \ S, multiplicity W x = q)
    (hlcount : ∀ x ∈ S \ C, multiplicity L x ≤ q + r)
    (hpair : ∀ i, (M a).Indep (↑((S \ L i) ∪ W i) : Set (Fin n)) ∧
      (M b).Indep (↑((S \ L i) ∪ W i) : Set (Fin n))) :
    ((k : ℝ) + 1 / (p : ℝ)) * f S ≥
      f (S ∪ C) + ((k : ℝ) - 1 + 1 / (p : ℝ)) * f (S ∩ C) := by
  classical
  let J : Finset (Fin k) := (univ.erase a).erase b
  have hj : J.card = k - 2 := by
    simp [J, card_erase_of_mem, Ne.symm hab]
    omega
  choose D hDs hDc hDm hDi using fun j ↦ extraExchange (M j) (hE j) S C (hS.1 j) (hC j)
    W hW (fun x hx ↦ (hwcount x hx).le)
  let Λ (i : Fin m) := L i ∪ J.biUnion (fun j ↦ D j i)
  have hΛ (i : Fin m) : Λ i ⊆ S \ C := by
    intro x hx
    simp only [Λ, mem_union, mem_biUnion] at hx
    rcases hx with hx | ⟨j, _, hx⟩
    · exact hL i hx
    · exact hDs j i hx
  have hΛcard (i : Fin m) : (Λ i).card ≤ 2 * k * p := calc
    _ ≤ (L i).card + (J.biUnion (fun j ↦ D j i)).card := card_union_le _ _
    _ ≤ (2 * p + 1) + ∑ j ∈ J, (D j i).card := Nat.add_le_add (hlcard i) card_biUnion_le
    _ ≤ (2 * p + 1) + ∑ _j ∈ J, (2 * p) :=
      Nat.add_le_add_left (sum_le_sum fun j _ ↦ (hDc j i).trans (hwcard i)) _
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul, hj]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left]
      nlinarith
  have hΛcount (x : Fin n) (hx : x ∈ S \ C) : multiplicity Λ x ≤ q + r + (k - 2) * q := by
    have hI (i : Fin m) : (if x ∈ Λ i then 1 else 0) ≤
        (if x ∈ L i then 1 else 0) + ∑ j ∈ J, (if x ∈ D j i then 1 else 0) := by
      by_cases hh : x ∈ Λ i
      · rcases (by simpa only [Λ, mem_union, mem_biUnion] using hh :
          x ∈ L i ∨ ∃ j ∈ J, x ∈ D j i) with hLi | ⟨j,hj',hx'⟩
        · simp [hh, hLi]
        · have hOne := Finset.single_le_sum (f := fun j ↦ if x ∈ D j i then (1 : ℕ) else 0)
            (fun j _ ↦ Nat.zero_le _) hj'
          simp only [hx', if_true] at hOne
          simp only [hh, if_true]
          omega
      · simp [hh]
    calc
      _ = ∑ i, if x ∈ Λ i then 1 else 0 := countAsSum Λ x
      _ ≤ ∑ i, ((if x ∈ L i then 1 else 0) + ∑ j ∈ J, (if x ∈ D j i then 1 else 0)) :=
        sum_le_sum fun i _ ↦ hI i
      _ = multiplicity L x + ∑ j ∈ J, multiplicity (D j) x := by
        simp only [sum_add_distrib, multiplicity, countAsSum]
        rw [Finset.sum_comm (s := (univ : Finset (Fin m))) (t := J)]
      _ ≤ q + r + ∑ _j ∈ J, q := Nat.add_le_add (hlcount x hx) (sum_le_sum fun j _ ↦ hDm j x)
      _ = _ := by simp [hj]
  have hGain (i : Fin m) : f (S ∪ W i) - f S ≤ f S - f (S \ Λ i) := by
    have hX : CommonIndependent M ((S \ Λ i) ∪ W i) := by
      intro j
      rcases eq_or_ne j a with rfl | hja
      · exact (hpair i).1.subset (by simp only [Finset.coe_union, Finset.coe_sdiff, Λ]; tauto_set)
      rcases eq_or_ne j b with rfl | hjb
      · exact (hpair i).2.subset (by simp only [Finset.coe_union, Finset.coe_sdiff, Λ]; tauto_set)
      have hj' : j ∈ J := by simp [J, hja, hjb]
      apply (hDi j i).subset
      have hd : D j i ⊆ Λ i := fun x hx ↦ mem_union_right _ (mem_biUnion.mpr ⟨j,hj',hx⟩)
      simp only [Finset.coe_union, Finset.coe_sdiff] at *
      have hd' : (↑(D j i) : Set (Fin n)) ⊆ ↑(Λ i) := hd
      tauto_set
    have hloc := hS.2 ((S \ Λ i) ∪ W i) ⟨hX, ?_, ?_⟩
    · have hsub := hf S ((S \ Λ i) ∪ W i)
      have hDis : Disjoint S (W i) := by
        rw [Finset.disjoint_left]
        exact fun x hxS hxW ↦ (mem_sdiff.mp (hW i hxW)).2 hxS
      have hU : S ∪ ((S \ Λ i) ∪ W i) = S ∪ W i := by
        ext x; simp; tauto
      have hN : S ∩ ((S \ Λ i) ∪ W i) = S \ Λ i := by
        ext x
        have hh : x ∈ S → x ∈ W i → False := fun hs hw ↦ Finset.disjoint_left.mp hDis hs hw
        simp only [mem_inter, mem_union, mem_sdiff]; tauto
      rw [hU, hN] at hsub
      linarith
    · apply le_trans (card_le_card (t := W i) ?_) (hwcard i)
      intro x hx
      simp only [mem_sdiff, mem_union] at hx
      tauto
    · apply le_trans (card_le_card (t := Λ i) ?_) (hΛcard i)
      intro x hx
      simp only [mem_sdiff, mem_union] at hx
      tauto
  have hAdds := lemma_1_1 f hf hf0 S C m q W hW hwcount
  have hDrops := boundedDeleteSum f hf hf0 S C Λ hΛ hΛcount (deletionValue hk hp f M hS)
  have hAll := hAdds.trans ((sum_le_sum fun i _ ↦ hGain i).trans hDrops)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by exact_mod_cast (Nat.cast_sub hk : ((k - 2 : ℕ) : ℝ) = _)
  rw [hq] at hAll
  push_cast at hAll
  rw [hcast] at hAll
  have hscale : (f (S ∪ C) - f S) ≤ ((k : ℝ) - 1 + 1 / (p : ℝ)) * (f S - f (S ∩ C)) := by
    apply (mul_le_mul_iff_right₀ (mul_pos hp' hr')).mp
    calc
      _ ≤ ((p : ℝ) * r + r + ((k : ℝ) - 2) * ((p : ℝ) * r)) * (f S - f (S ∩ C)) := hAll
      _ = _ := by field_simp; ring
  linarith

end LeeSviridenkoVondrak.LocalSearch

open LeeSviridenkoVondrak.LocalSearch in
theorem solution {n k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (f : Finset (Fin n) → ℝ) (hf : NonmonotoneSubmod.Shared.Submodular f)
    (hf0 : Nonnegative f) (M : Fin k → Matroid (Fin n))
    (hE : ∀ j, (M j).E = Set.univ) (S C : Finset (Fin n))
    (hC : CommonIndependent M C)
    (hS : ExactLocalOptimum f M p S) :
    ((k : ℝ) + 1 / (p : ℝ)) * f S ≥
      f (S ∪ C) + ((k : ℝ) - 1 + 1 / (p : ℝ)) *
        (if C ⊆ S then f C else f (S ∩ C)) := by
  classical
  have heq : (if C ⊆ S then f C else f (S ∩ C)) = f (S ∩ C) := by
    by_cases h : C ⊆ S
    · rw [if_pos h, inter_eq_right.mpr h]
    · exact if_neg h
  rw [heq]
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := fun he ↦ by have hh := congrArg Fin.val he; simp [a,b] at hh
  obtain ⟨m,W,L,hFam,hW,hL⟩ := pairFamily hp (M a) (M b) (hE a) (hE b) S C
    (hS.1 a) (hS.1 b) (hC a) (hC b)
  apply exchangeAccounting hk hp (show 0 < 2^(n+n) by positivity) rfl f hf hf0 M hE S C hC hS a b hab W L
    (fun i ↦ (hFam i).1) (fun i ↦ (hFam i).2.1) (fun i ↦ (hFam i).2.2.1) (fun i ↦ (hFam i).2.2.2.1) hW
  · intro x hx
    simpa only [add_mul, one_mul] using hL x hx
  · exact fun i ↦ (hFam i).2.2.2.2
