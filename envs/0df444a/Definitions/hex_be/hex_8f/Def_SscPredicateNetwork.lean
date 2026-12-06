-- Prove2me | Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
-- name    : SscPredicateNetwork
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:46.842994+00:00
-- url     : https://prove2.me/theorems/be8f52b6-e082-5bd4-bbf5-75a4b8150372
-- title:
--   Counting accepted edge assignments
-- statement:
--   The constant contraction over a bipartite network equals the number of assignments accepted by both sides.

import Definitions.hex_5b.hex_e4.Def_SscPredicateVertex
import Definitions.hex_aa.hex_21.Def_SscPascalTape
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Ssc.PredicateNetwork

open D1 WordCode PredicateVertex

def check (b : Predicate) (I : D1.Input) (x : Fin I.edges→Bool) :=
  (List.finRange I.left).all (fun j=>b (I.leftDescription j) ((I.leftPort j).map x)) &&
  (List.finRange I.right).all (fun j=>b (I.rightDescription j) ((I.rightPort j).map x))

def count (b : Predicate) (I : D1.Input) := (Finset.univ.filter (fun x=>check b I x)).card

def network {l r e : ℕ} (s : ℕ) (ends : Fin e→Fin l×Fin r) (L : Fin l→List Bool) (R : Fin r→List Bool) : D1.Input :=
  ⟨s,e+1,1,l,r,e,fun v=>(List.finRange e).filter (fun j=>decide ((ends j).1=v)),
    fun v=>(List.finRange e).filter (fun j=>decide ((ends j).2=v)),L,R⟩

theorem product {R : Type} [CommSemiring R] {n : ℕ} (f : Fin n→Bool) :
    Finset.univ.prod (fun i=>if f i then (1:R) else 0)=(if (List.finRange n).all f then 1 else 0) := by
  classical
  by_cases ok : ∀i,f i=true
  · have pass : (List.finRange n).all f=true := List.all_eq_true.mpr (fun i _=>ok i)
    simp [ok,pass]
  · obtain ⟨i,no⟩ := Classical.not_forall.mp ok
    have reject : ¬(List.finRange n).all f=true := fun sat=>no (List.all_eq_true.mp sat i (List.mem_finRange _))
    rw [if_neg reject]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [no])

theorem truth (b : Predicate) (I : D1.Input) (v : Vertex I) (args : List Bool) :
    PredicateVertex.entry b I v args=if b (desc I v) args then 1 else 0 := by
  cases v' : b (desc I v) args <;> simp [PredicateVertex.entry,v',bitsValue]

theorem contraction (b : Predicate) (I : D1.Input) (one : I.ell=1) :
    D1.value I (PredicateVertex.entry b I)=Polynomial.C (count b I : D1.Coeff I) := by
  let R := Polynomial (D1.Coeff I)
  have term (x : Fin I.edges→Bool) :
      Finset.univ.prod (fun j=>PredicateVertex.entry b I (.inl j) ((I.leftPort j).map x)) *
      Finset.univ.prod (fun j=>PredicateVertex.entry b I (.inr j) ((I.rightPort j).map x))=
      (if check b I x then (1:R) else 0) := by
    simp_rw [truth]
    rw [product,product]
    dsimp only [desc,Sum.elim_inl,Sum.elim_inr,check]
    have join (a d : Bool) : (if a then (1:R) else 0)*(if d then 1 else 0)=(if a && d then 1 else 0) := by
      cases a <;> cases d <;> simp
    exact join _ _
  have total : Finset.univ.sum (fun x : Fin I.edges→Bool=>if check b I x then (1:R) else 0)=(count b I:R) :=
    (Finset.natCast_card_filter _ _).symm
  unfold D1.value; simp_rw [term]; rw [total,one]
  change (count b I : Polynomial (D1.Coeff I)).modByMonic (Polynomial.X^(1:ℕ))=_
  simp [Polynomial.modByMonic_X]

theorem record (b : Predicate) (I : D1.Input) (one : I.ell=1) :
    D1.record I (D1.value I (PredicateVertex.entry b I))=PascalTape.digit I.prec (count b I) := by
  rw [contraction b I one]
  exact constantRecord I _ one

theorem recovery (b : Predicate) (I : D1.Input) (precision : I.prec=I.edges+1) :
    bitsValue (PascalTape.digit I.prec (count b I))=count b I := by
  have all_ := Finset.card_le_univ (Finset.univ.filter (fun x=>check b I x))
  have lim : count b I≤2^I.edges := by simpa [count,Fintype.card_fun] using all_
  have bound : count b I<2^I.prec := by rw [precision,pow_succ]; have pos := Nat.two_pow_pos I.edges; omega
  rw [PascalTape.digit,BinaryMagnitude.valueEncoding,ZMod.val_natCast,Nat.mod_eq_of_lt bound]

theorem positive (b : Predicate) (I : D1.Input) : 0<count b I ↔ ∃x,check b I x=true := by
  simp [count,Finset.card_pos,Finset.Nonempty]

end Ssc.PredicateNetwork


