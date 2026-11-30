-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.merge_initial_alternation_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:18.52675+00:00
-- url     : https://prove2.me/submissions/d82cb1de-c3d7-4403-acf9-7a66367f2372

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

/-- One quantified block, using the same polarity convention as AltLen. -/
def Q (b : Bool) (α : Type) (P : α → Prop) : Prop :=
  if b then ∃ x,P x else ∀ x,P x

theorem q_surjective (b : Bool) {α β : Type} (f : α → β) (hf : Function.Surjective f)
    (P : β → Prop) : Q b α (fun x => P (f x)) ↔ Q b β P := by
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h y => let ⟨x,hx⟩ := hf y; hx ▸ h x,fun h x => h (f x)⟩
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · exact fun ⟨x,hx⟩ => ⟨f x,hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,hy⟩

theorem q_forall_product (b : Bool) {J : Type} (X : J → Type)
    (hne : ∀ j,Nonempty (X j)) (P : ∀ j,X j → Prop) :
    (∀ j,Q b (X j) (P j)) ↔ Q b (∀ j,X j) (fun f => ∀ j,P j (f j)) := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    constructor
    · exact fun h f j => h j (f j)
    · intro h j x
      let f : ∀ k,X k := fun k => if hk : k=j then hk.symm ▸ x else Classical.choice (hne k)
      simpa [f] using h f j
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
    · exact fun ⟨f,hf⟩ j => ⟨f j,hf j⟩

abbrev ExactWord (n : ℕ) := {w : Word // w.length=n}

def defaultWord (n : ℕ) : ExactWord n := ⟨List.replicate n false,by simp⟩

def pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (v : ∀ j,ExactWord (a j)) : Word :=
  (List.ofFn (fun j => (v j).val ++ List.replicate (B-a j) false)).flatten

theorem padded_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((v j).val ++ List.replicate (B-a j) false).length=B := by
  simp only [List.length_append,List.length_replicate,(v j).property]
  have hj := hab j
  omega

theorem pack_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) : (pack a B v).length=N*B := by
  simp only [pack,List.length_flatten,List.map_ofFn]
  change (List.ofFn (fun j : Fin N => ((v j).val ++ List.replicate (B-a j) false).length)).sum=N*B
  simp_rw [padded_length a B hab v]
  simp

private theorem chunk_flatten (X : List Word) (B j : ℕ) (hj : j<X.length)
    (hlen : ∀ w∈X,w.length=B) :
    (X.flatten.drop (j*B)).take B=X.getD j [] := by
  induction X generalizing j with
  | nil => simp at hj
  | cons a X ih =>
    have ha := hlen a List.mem_cons_self
    cases j with
    | zero => simpa [ha] using (show ((a++X.flatten).take a.length)=a by simp)
    | succ j =>
      have hh := ih j (by simpa using hj) (fun w hw => hlen w (List.mem_cons_of_mem a hw))
      have he : a.drop (j*B+B)=[] := List.drop_eq_nil_iff.mpr (by omega)
      simpa [Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh

theorem project_pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((pack a B v).drop (j.val*B)).take (a j)=(v j).val := by
  have hh := chunk_flatten
    (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)) B j.val
    (by simpa using j.isLt) (by
      intro w hw
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
      exact padded_length a B hab v k)
  have hd : (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)).getD j.val []=
      (v j).val ++ List.replicate (B-a j) false := by
    rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  rw [hd] at hh
  have ht := congrArg (List.take (a j)) hh
  simp only [List.take_take,Nat.min_eq_left (hab j)] at ht
  simpa only [pack,← (v j).property,List.take_left] using ht

def project {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (w : ExactWord (N*B)) (j : Fin N) : ExactWord (a j) :=
  ⟨(w.val.drop (j.val*B)).take (a j),by
    have hh : (j.val+1)*B≤N*B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
    simp only [List.length_take,List.length_drop,w.property]
    apply Nat.min_eq_left
    have hj := hab j
    have hh' : j.val*B+B≤N*B := by simpa [Nat.add_mul] using hh
    omega⟩

theorem project_surjective {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B) :
    Function.Surjective (project a B hab) := by
  intro v
  refine ⟨⟨pack a B v,pack_length a B hab v⟩,?_⟩
  funext j
  apply Subtype.ext
  exact project_pack a B hab v j

theorem word_quantifier_product {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (b : Bool) (P : ∀ j,ExactWord (a j) → Prop) :
    (∀ j,Q b (ExactWord (a j)) (P j)) ↔
      Q b (ExactWord (N*B)) (fun w => ∀ j,P j (project a B hab w j)) := by
  exact (q_forall_product b _ (fun j => ⟨defaultWord (a j)⟩) P).trans
    (q_surjective b (project a B hab) (project_surjective a B hab) (fun v => ∀ j,P j (v j))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

 theorem q_congr (b : Bool) {α : Type} (P P' : α → Prop) (h : ∀ x,P x↔P' x) :
     Q b α P ↔ Q b α P' := by
   cases b <;> simp only [Q,Bool.false_eq_true,↓reduceIte]
   · exact forall_congr' h
   · exact exists_congr h

 theorem altLen_cons_Q (n : ℕ) (ns : List ℕ) (b : Bool) (P : List Word → Prop) :
     AvgPHETH.AltLen (n::ns) b P ↔
       Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ws => P (w.val::ws))) := by
   cases b with
   | false =>
     simp only [AvgPHETH.AltLen,Q,Bool.false_eq_true,↓reduceIte,Bool.not_false]
     exact ⟨fun h w => h w.val w.property,fun h w hw => h ⟨w,hw⟩⟩
   | true =>
     simp only [AvgPHETH.AltLen,Q,↓reduceIte,Bool.not_true]
     exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩,fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩⟩

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem q_pair (b : Bool) {α β : Type} (P : α → β → Prop) :
    Q b α (fun x => Q b β (P x)) ↔ Q b (α×β) (fun p => P p.1 p.2) := by
  cases b <;> simp [Q]

def splitWord (A B : ℕ) (w : ExactWord (A+B)) : ExactWord A × ExactWord B :=
  (⟨w.val.take A,by simp [List.length_take,w.property]⟩,
   ⟨w.val.drop A,by simp [List.length_drop,w.property]⟩)

theorem splitWord_surjective (A B : ℕ) : Function.Surjective (splitWord A B) := by
  rintro ⟨u,v⟩
  refine ⟨⟨u.val++v.val,by simp [u.property,v.property]⟩,?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · simp [splitWord,← u.property,List.take_left]
  · simp [splitWord,← u.property,List.drop_left]

theorem q_merge_words (b : Bool) (A B : ℕ) (P : ExactWord A → ExactWord B → Prop) :
    Q b (ExactWord A) (fun u => Q b (ExactWord B) (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => P (splitWord A B w).1 (splitWord A B w).2) := by
  exact (q_pair b P).trans (q_surjective b (splitWord A B) (splitWord_surjective A B)
    (fun p => P p.1 p.2)).symm

theorem altLen_merge_first_block (b : Bool) (A B : ℕ) (bs : List ℕ)
    (P : ExactWord A → List Word → Prop) :
    Q b (ExactWord A) (fun u => AvgPHETH.AltLen (B::bs) b (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => AvgPHETH.AltLen bs (!b)
        (fun ys => P (splitWord A B w).1 ((splitWord A B w).2.val::ys))) := by
  exact (q_congr b _ _ (fun u => altLen_cons_Q B bs b (P u))).trans
    (q_merge_words b A B (fun u v => AvgPHETH.AltLen bs (!b) (fun ys => P u (v.val::ys))))

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open QuantifierProduct

theorem solution (b : Bool) (A B : ℕ) (bs : List ℕ) (V : Word → List Word → Prop) :
    (if b then ∃ a : Word,a.length=A ∧ AvgPHETH.AltLen (B::bs) b (V a)
     else ∀ a : Word,a.length=A → AvgPHETH.AltLen (B::bs) b (V a)) ↔
      AvgPHETH.AltLen ((A+B)::bs) b
        (fun ys => V ((ys.headD []).take A) ((ys.headD []).drop A::ys.tail)) := by
  let P : ExactWord A → List Word → Prop := fun a => V a.val
  have hfirst : (if b then ∃ a : Word,a.length=A ∧ AvgPHETH.AltLen (B::bs) b (V a)
      else ∀ a : Word,a.length=A → AvgPHETH.AltLen (B::bs) b (V a)) ↔
      Q b (ExactWord A) (fun a => AvgPHETH.AltLen (B::bs) b (P a)) := by
    cases b with
    | false =>
      change (∀ a : Word,a.length=A → AvgPHETH.AltLen (B::bs) false (V a)) ↔
        ∀ a : ExactWord A,AvgPHETH.AltLen (B::bs) false (V a.val)
      exact ⟨fun h a => h a.val a.property,fun h a ha => h ⟨a,ha⟩⟩
    | true =>
      change (∃ a : Word,a.length=A ∧ AvgPHETH.AltLen (B::bs) true (V a)) ↔
        ∃ a : ExactWord A,AvgPHETH.AltLen (B::bs) true (V a.val)
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨⟨a,ha⟩,h⟩
      · rintro ⟨a,h⟩
        exact ⟨a.val,a.property,h⟩
  have hmerge := altLen_merge_first_block b A B bs P
  have hlast : Q b (ExactWord (A+B))
      (fun w => AvgPHETH.AltLen bs (!b)
        (fun ys => P (splitWord A B w).1 ((splitWord A B w).2.val::ys))) ↔
      AvgPHETH.AltLen ((A+B)::bs) b
        (fun ys => V ((ys.headD []).take A) ((ys.headD []).drop A::ys.tail)) := by
    simpa only [P,splitWord,List.headD_cons,List.tail_cons] using
      (altLen_cons_Q (A+B) bs b
        (fun ys => V ((ys.headD []).take A) ((ys.headD []).drop A::ys.tail))).symm
  exact hfirst.trans (hmerge.trans hlast)
end
