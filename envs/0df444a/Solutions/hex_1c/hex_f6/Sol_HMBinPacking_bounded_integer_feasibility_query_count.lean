-- Prove2me | solution 1 for HMBinPacking.bounded_integer_feasibility_query_count
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:55:15.402427+00:00
-- url     : https://prove2.me/submissions/a54041c1-c272-4197-9fca-941646209333

import Mathlib
import Theorems.hex_2f.hex_b1.Thm_IntegerLattice_finite_centerpoint
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles

open HMBinPacking ExponomialAssortment.FPTAS

namespace LatticeQuery
noncomputable section
private abbrev Grid (n : ℕ) := Fin n → ℤ
private abbrev Coeff (n : ℕ) := Fin n → ℚ
private def midClosed {n : ℕ} (A : Finset (Grid n)) :=
  ∀ x∈A, ∀ y∈A, (∀ i, x i%2=y i%2) → (fun i => (x i+y i)/2) ∈ A
private abbrev dot {n : ℕ} (a : Coeff n) (x : Grid n) := ∑ i, a i*(x i : ℚ)
private def pick {n : ℕ} (A : Finset (Grid n)) : Grid n := open Classical in
  if h : A.Nonempty ∧ midClosed A then Classical.choose (IntegerLattice.finite_centerpoint A h.1 h.2)
  else 0
private lemma deep {n : ℕ} {A : Finset (Grid n)} (hn : A.Nonempty) (hm : midClosed A) :
    pick A∈A ∧ ∀ a : Coeff n, ∀ b : ℚ, b<dot a (pick A) →
      A.card ≤ 2^n * (A.filter (fun x => b<dot a x)).card := by
  rw [pick,dif_pos ⟨hn,hm⟩]
  exact Classical.choose_spec (IntegerLattice.finite_centerpoint A hn hm)

private def box (n U : ℕ) : Finset (Grid n) := Fintype.piFinset (fun _ => Finset.Icc (-(U:ℤ)) (U:ℤ))
private lemma inBox {n U : ℕ} (x : Grid n) : x∈box n U ↔ ∀ i, -(U:ℤ) ≤ x i ∧ x i ≤ U := by
  simp [box,Fintype.mem_piFinset]
private lemma boxClosed (n U : ℕ) : midClosed (box n U) := by
  intro x hx y hy _; apply (inBox _).mpr
  intro i; have a := (inBox _).mp hx i; have b := (inBox _).mp hy i; constructor <;> omega

private lemma cutClosed {n : ℕ} (S : Finset (Grid n)) (hm : midClosed S) (a : Coeff n) (b : ℚ) :
    midClosed (S.filter fun z => dot a z≤b) := by
  intro x hx y hy hs
  obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hm x hx y hy hs,?_⟩
  have eq : 2*dot a (fun i => (x i+y i)/2)=dot a x+dot a y := by
    rw [dot,dot,dot,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (2:ℤ)*((x i+y i)/2)=x i+y i := by have := hs i; omega
    have hr : (2:ℚ)*(((x i+y i)/2:ℤ):ℚ)=(x i:ℚ)+(y i:ℚ) := by exact_mod_cast hi
    linear_combination (a i)*hr
  linarith

private theorem halves {s : ℕ → ℕ} {C : ℕ} (hc : 0<C)
    (mono : ∀ i, s (i+1) ≤ s i) (cut : ∀ i, s i ≤ C*(s i-s (i+1))) :
    s ((s 0).size*C)=0 := by
  have segment (a k : ℕ) : k*s (a+k) + C*s (a+k) ≤ C*s a := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i := a+k
      have hm := mono i
      have h := cut i
      rw [Nat.mul_sub, Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ hm)] at h
      change (k+1)*s (i+1)+C*s (i+1) ≤ C*s a
      rw [Nat.succ_mul]
      have hk := Nat.mul_le_mul_left k hm
      change k*s i + C*s i ≤ C*s a at ih
      omega
  have half (a : ℕ) : 2*s (a+C)≤ s a := by
    have h : C*(2*s (a+C)) ≤ C*s a := by nlinarith only [segment a C]
    exact Nat.le_of_mul_le_mul_left h hc
  have epoch (j : ℕ) : 2^j*s (j*C)≤ s 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Nat.mul_le_mul_left (2^j) (half (j*C))
      rw [Nat.succ_mul,pow_succ,Nat.mul_assoc]
      exact h.trans ih
  have e := epoch (s 0).size
  have z := Nat.lt_size_self (s 0)
  by_contra hn
  have hpos : 0<s ((s 0).size*C) := by omega
  have hh := Nat.le_mul_of_pos_right (2^(s 0).size) hpos
  omega

private abbrev query {n : ℕ} (x : Grid n) := encVec (fun i => (x i : ℚ))
private def validReply {n : ℕ} (Q : Set (Fin n → ℝ)) (O : List Bool → List Bool) (z : Grid n) :
    Option (Coeff n × ℚ) → Prop
  | none => O (query z)=[true] ∧ zCast z∈Q
  | some (a,b) => O (query z)=false::(encVec a++encodeRat b) ∧
    (∀ x ∈ Q, ∑ i,(a i : ℝ)*x i≤(b : ℝ)) ∧ b<dot a z

private theorem replyExists {n : ℕ} (Q : Set (Fin n→ℝ)) (O : List Bool→List Bool)
    (correct : ∀ y : Coeff n, IsSepAnswer Q y (O (encVec y))) (x : Grid n) :
    ∃ r, validReply Q O x r := by
  have ans := correct (fun i => (x i : ℚ))
  rcases ans with ⟨eq,mem⟩|⟨a,b,eq,all,cut⟩
  · refine ⟨none,eq,?_⟩
    have ee : qCast (fun i => (x i : ℚ)) = zCast x := by funext i; simp [qCast,zCast]
    exact ee ▸ mem
  · refine ⟨some (a,b),eq,all,?_⟩
    change b < ∑ i, a i*(x i : ℚ)
    exact_mod_cast cut

private def next {n : ℕ} (reply : Grid n→ Option (Coeff n×ℚ)) (A : Finset (Grid n)) :=
  match reply (pick A) with
  | none => ∅
  | some (a,b) => A.filter (fun z => dot a z≤b)
private theorem previous {n : ℕ} (r : Grid n → Option (Coeff n×ℚ)) (A : Finset (Grid n)) :
    next r A ⊆ A := by
  cases e : r (pick A) with
  | none => simp [next,e]
  | some p => exact (by simpa [next,e] using Finset.filter_subset (fun x => dot p.1 x≤p.2) A)
private theorem stillClosed {n : ℕ} (r : Grid n → Option (Coeff n×ℚ)) (A : Finset (Grid n)) (h : midClosed A) :
    midClosed (next r A) := by
  cases e : r (pick A) with
  | none => simp [next,e,midClosed]
  | some p => simpa only [next,e] using cutClosed A h p.1 p.2
private theorem removes {n : ℕ} (Q : Set (Fin n→ℝ)) (O : List Bool→List Bool)
    (r : Grid n→Option (Coeff n×ℚ)) (good : ∀ z, validReply Q O z (r z)) (A : Finset (Grid n)) (h : midClosed A) :
    A.card ≤ 2^n*(A.card-(next r A).card) := by
  by_cases hn : A.Nonempty
  · cases e : r (pick A) with
    | none =>
      simp only [next,e,Finset.card_empty,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    | some p =>
      obtain ⟨a,b⟩ := p
      have ans := good (pick A)
      rw [e] at ans
      have hc := (deep hn h).2 a b ans.2.2
      let keep := fun x : Grid n => dot a x≤b
      have part : (A.filter keep).card + (A.filter fun z => b<dot a z).card = A.card := by
        simpa only [keep,not_le] using (Finset.card_filter_add_card_filter_not (s := A) (p := keep))
      simp only [next,e]
      change A.card ≤ 2^n*(A.card-(A.filter keep).card)
      rwa [show A.card-(A.filter keep).card=(A.filter fun z=>b<dot a z).card by omega]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private lemma queryLength {n U : ℕ} {x : Grid n} (hx : x∈box n U) :
    (query x).length ≤ n*(2*U.size+5) := by
  have el (t : ℤ) : enc (t : ℚ)=2*t.natAbs.size+5 := by
    simp [enc,encodeRat,encodeInt,encodeNat,Nat.size_eq_bits_len] <;> omega
  have es (i : Fin n) : (x i).natAbs ≤ U := by
    have h := (inBox _).mp hx i
    have hi : |x i| ≤ (U:ℤ) := abs_le.mpr h
    exact_mod_cast (show ((x i).natAbs:ℤ) ≤ (U:ℤ) by simpa only [Int.natCast_natAbs] using hi)
  have eq : (query x).length=∑ i, enc (x i : ℚ) := by simp [query,encVec,enc,List.sum_ofFn,Function.comp_def]
  rw [eq]
  calc
    _ ≤ ∑ _i : Fin n, (2*U.size+5) := Finset.sum_le_sum (fun i _ => by
      rw [el]; have h := Nat.size_le_size (es i); omega)
    _ = _ := by simp
private lemma boxSize (n U : ℕ) : (box n U).card.size ≤ n*(U.size+1)+1 := by
  have es : (Finset.Icc (-(U:ℤ)) (U:ℤ)).card=2*U+1 := by
    have hh := Int.card_Icc_of_le (a := -(U:ℤ)) (b := (U:ℤ)) (by omega)
    omega
  have ec : (box n U).card=(2*U+1)^n := by simp [box,Fintype.card_piFinset,es]
  rw [ec,Nat.size_le]
  have h := Nat.lt_size_self U
  have hbase : 2*U+1 ≤ 2^(U.size+1) := by rw [pow_succ]; omega
  have hp := Nat.pow_le_pow_left hbase n
  rw [← pow_mul,Nat.mul_comm (U.size+1) n] at hp
  rw [pow_succ]
  have pos : 0<2^(n*(U.size+1)) := by positivity
  omega

private theorem transcript {n : ℕ} (U : ℕ) (Q : Set (Fin n→ℝ))
    (bounded : ∀ x∈Q, ∀ i, |x i| ≤ (U:ℝ)) (O : List Bool→List Bool)
    (correct : ∀ y : Coeff n, IsSepAnswer Q y (O (encVec y))) :
    ∃ (t : ℕ) (A : ℕ → Finset (Grid n)), A 0=box n U ∧ t ≤ 2^n*(n*(U.size+1)+1) ∧
      (∀ j<t, let x := pick (A j)
        x∈A j ∧ (query x).length≤n*(2*U.size+5) ∧
          ∃ (a : Coeff n) (b : ℚ), O (query x)=false::(encVec a++encodeRat b) ∧
            (∀ z∈Q, ∑ i,(a i:ℝ)*z i≤(b:ℝ)) ∧ b<dot a x ∧ A (j+1)=(A j).filter (fun u => dot a u≤b)) ∧
      ((A t=∅ ∧ ∀ x : Grid n, zCast x∉Q) ∨
        (pick (A t)∈A t ∧ (query (pick (A t))).length≤n*(2*U.size+5) ∧
          O (query (pick (A t)))=[true] ∧ zCast (pick (A t))∈Q)) := by
  classical
  choose r hg using (replyExists Q O correct)
  let A := fun j : ℕ => (next r)^[j] (box n U)
  have a0 : A 0=box n U := rfl
  have succ (j : ℕ) : A (j+1)=next r (A j) := Function.iterate_succ_apply' ..
  have closed (j : ℕ) : midClosed (A j) := by
    induction j with
    | zero => exact boxClosed n U
    | succ j ih => rw [succ]; exact stillClosed r _ ih
  have in0 (j : ℕ) : A j ⊆ box n U := by
    induction j with
    | zero => exact Finset.Subset.rfl
    | succ j ih => rw [succ]; exact (previous r _).trans ih
  have last := halves (s := fun j => (A j).card) (C := 2^n) (by positivity)
    (fun j => by rw [succ]; exact Finset.card_le_card (previous r _))
    (fun j => by rw [succ]; exact removes Q O r hg _ (closed j))
  let stop := fun j : ℕ => A j=∅ ∨ r (pick (A j))=none
  have ex : ∃ j, stop j := ⟨_,Or.inl (Finset.card_eq_zero.mp last)⟩
  let t := Nat.find ex
  have lim : t ≤ (A 0).card.size*2^n := Nat.find_min' ex (Or.inl (Finset.card_eq_zero.mp last))
  have before (j : ℕ) (hj : j<t) : (A j).Nonempty ∧ r (pick (A j))≠none := by
    have hn := Nat.find_min ex hj
    exact ⟨Finset.nonempty_iff_ne_empty.mpr (fun e => hn (Or.inl e)),fun e => hn (Or.inr e)⟩
  have survives (j : ℕ) : j≤t → ∀ x : Grid n, zCast x∈Q → x∈A j := by
    induction j with
    | zero =>
      intro _ x h
      apply (inBox x).mpr
      intro i
      have hi := bounded _ h i
      change |(x i:ℝ)| ≤ (U:ℝ) at hi
      obtain ⟨l,u⟩ := abs_le.mp hi
      exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
    | succ j ih =>
      intro hj x hx
      have b := before j (by omega)
      obtain ⟨⟨a,u⟩,he⟩ := Option.ne_none_iff_exists'.mp b.2
      have g := hg (pick (A j))
      rw [he] at g
      rw [succ,next,he]
      refine Finset.mem_filter.mpr ⟨ih (by omega) x hx,?_⟩
      have hz := g.2.1 (zCast x) hx
      change ∑ i, (a i:ℝ)*(x i:ℝ) ≤ (u:ℝ) at hz
      exact_mod_cast hz
  refine ⟨t,A,a0,?_,?_,?_⟩
  · rw [Nat.mul_comm] at lim
    exact lim.trans (Nat.mul_le_mul_left _ (boxSize n U))
  · intro j hj
    have b := before j hj
    have hx := (deep b.1 (closed j)).1
    obtain ⟨⟨a,α⟩,he⟩ := Option.ne_none_iff_exists'.mp b.2
    have g := hg (pick (A j))
    rw [he] at g
    exact ⟨hx,queryLength (in0 j hx),a,α,g.1,g.2.1,g.2.2,by rw [succ,next,he]⟩
  · by_cases e : A t=∅
    · exact Or.inl ⟨e,fun x hx => by simpa [e] using survives t le_rfl x hx⟩
    · have hstop : stop t := Nat.find_spec ex
      have er := hstop.resolve_left e
      have g := hg (pick (A t))
      rw [er] at g
      have hx := (deep (Finset.nonempty_iff_ne_empty.mpr e) (closed t)).1
      exact Or.inr ⟨hx,queryLength (in0 t hx),g.1,g.2⟩

end
end LatticeQuery

theorem solution (n : ℕ) :
    ∃ choosePoint : Finset (Fin n → ℤ) → (Fin n → ℤ), ∀ (U : ℕ) (Q : Set (Fin n → ℝ)),
      (∀ x∈Q, ∀ i, |x i| ≤ (U:ℝ)) → ∀ O : List Bool → List Bool,
      (∀ y : Fin n → ℚ, IsSepAnswer Q y (O (encVec y))) →
      ∃ (t : ℕ) (A : ℕ → Finset (Fin n → ℤ)),
        A 0 = Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(U:ℤ)) (U:ℤ)) ∧
        t ≤ 2^n*(n*(U.size+1)+1) ∧
        (∀ j<t, let x := choosePoint (A j)
          let q := encVec (fun i => (x i : ℚ))
          x∈A j ∧ q.length≤n*(2*U.size+5) ∧
            ∃ (a : Fin n → ℚ) (b : ℚ), O q=false::(encVec a++encodeRat b) ∧
              (∀ z∈Q, ∑ i, (a i:ℝ)*z i ≤ (b:ℝ)) ∧ b < ∑ i, a i*(x i : ℚ) ∧
              A (j+1) = (A j).filter (fun u => ∑ i, a i*(u i : ℚ) ≤ b)) ∧
        ((A t=∅ ∧ ∀ x : Fin n → ℤ, zCast x ∉ Q) ∨
          (let x := choosePoint (A t)
           let q := encVec (fun i => (x i : ℚ))
           x∈A t ∧ q.length≤n*(2*U.size+5) ∧ O q=[true] ∧ zCast x∈Q)) := by
  exact ⟨LatticeQuery.pick,fun U Q h O ho => LatticeQuery.transcript U Q h O ho⟩
