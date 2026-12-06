-- Prove2me | Definitions.hex_44.hex_48.Def_SscCoverCapacity
-- name    : SscCoverCapacity
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:22.955821+00:00
-- url     : https://prove2.me/theorems/4448df75-fedb-5977-9526-31a1c6b52066
-- title:
--   Incidences in rows and columns
-- statement:
--   Bound the total number of true incidences and those belonging to each vertex group.

import Definitions.hex_4f.hex_af.Def_SscCoverPool

namespace Ssc.CoverCapacity

open CoverGrid CoverProjection

variable {n m z : ℕ} (D : CoverGrid.Data n m z)

def fiber {a : ℕ} (f : Fin a→Fin z) (p : Fin z) := Finset.univ.filter (fun i=>f i=p)

theorem sumColumns (T : Selection D) (q : Fin z) :
    Finset.univ.sum (fun u : Fin n=>rightCount D T q u.val)=Finset.univ.sum (fun p=>(T p q).card) := by
  unfold rightCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have eq := Finset.card_eq_sum_card_fiberwise (f:=fun j=>(D.edge p.val q.val j).2)
    (s:=T p q) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
  simpa only [Fin.val_inj] using eq.symm

theorem quotaColumn (T : Selection D) (q : Fin z) (good : colOK D T q) :
    Finset.univ.sum (fun p=>(T p q).card)=(fiber D.col q).card := by
  rw [←sumColumns]
  calc
    _ = Finset.univ.sum (fun u : Fin n=>if D.col u=q then 1 else 0) := Finset.sum_congr rfl (fun u _=>good u)
    _ = _ := (Finset.natCast_card_filter _ _).symm

theorem quotaTotal (T : Selection D) (good : ∀q,colOK D T q) :
    Finset.univ.sum (fun p=>Finset.univ.sum (fun q=>(T p q).card))=n := by
  rw [Finset.sum_comm]
  simp_rw [quotaColumn D T _ (good _)]
  have eq := Finset.card_eq_sum_card_fiberwise (f:=D.col) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
  simpa only [Finset.card_univ,Fintype.card_fin,fiber] using eq.symm

theorem quotaBounds (T : Selection D) (good : ∀q,colOK D T q) (p q : Fin z) :
    (T p q).card≤n ∧ (usedRow (project D T) p).card≤n := by
  let a (i : Fin z) := Finset.univ.sum (fun j=>(T i j).card)
  have total := quotaTotal D T good
  have row : a p≤n := (Finset.single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ p)).trans_eq total
  have part : (T p q).card≤a p := Finset.single_le_sum (f:=fun j=>(T p j).card) (fun _ _=>Nat.zero_le _) (Finset.mem_univ q)
  refine ⟨part.trans row,?_⟩
  calc
    _ ≤ (Finset.univ.biUnion (project D T p)).card := Finset.card_image_le
    _ ≤ Finset.univ.sum (fun j=>(project D T p j).card) := Finset.card_biUnion_le
    _ ≤ a p := Finset.sum_le_sum (fun _ _=>Finset.card_image_le)
    _ ≤ n := row

theorem rowEdges {sets row} (layout : Incidences D sets row) (p : Fin z) :
    Finset.univ.sum (fun q : Fin z=>D.sizes p.val q.val)≤(fiber row p).sum (fun i=>(sets i).card) := by
  classical
  let source := Finset.univ.sigma (fun q : Fin z=>(Finset.univ : Finset (Fin (D.sizes p.val q.val))))
  let dest := (fiber row p).sigma sets
  let code (a : (q : Fin z) × Fin (D.sizes p.val q.val)) : (i : Fin m) × Fin n :=
    ⟨(D.edge p.val a.1.val a.2).1,(D.edge p.val a.1.val a.2).2⟩
  have left : source.card=Finset.univ.sum (fun q : Fin z=>D.sizes p.val q.val) := by simp [source,Finset.card_sigma]
  have right : dest.card=(fiber row p).sum (fun i=>(sets i).card) := Finset.card_sigma ..
  rw [←left,←right]
  apply Finset.card_le_card_of_injOn code
  · rintro ⟨q,j⟩ _
    have ok := layout.endpoints p q j
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok.1⟩,ok.2.2⟩
  · rintro ⟨q,j⟩ _ ⟨t,v⟩ _ eq
    have a : (D.edge p.val q.val j).1=(D.edge p.val t.val v).1 := congrArg Sigma.fst eq
    have b : (D.edge p.val q.val j).2=(D.edge p.val t.val v).2 := congrArg (fun h : (_ : Fin m) × Fin n=>h.2) eq
    have same : q=t := (layout.endpoints p q j).2.1.symm.trans ((congrArg D.col b).trans (layout.endpoints p t v).2.1)
    subst t
    have edge : j=v := layout.unique p q (Prod.ext a b)
    subst v; rfl

theorem totalEdges {sets row} (layout : Incidences D sets row) (k : ℕ) (bounded : ∀i,(sets i).card≤k) :
    Finset.univ.sum (fun p : Fin z=>Finset.univ.sum (fun q : Fin z=>D.sizes p.val q.val))≤k*m := by
  have rowBound (p : Fin z) : Finset.univ.sum (fun q : Fin z=>D.sizes p.val q.val)≤(fiber row p).card*k := by
    refine (rowEdges D layout p).trans ?_
    exact (Finset.sum_le_sum (g:=fun _=>k) (fun i _=>bounded i)).trans_eq (by simp)
  calc
    _ ≤ Finset.univ.sum (fun p=>(fiber row p).card*k) := Finset.sum_le_sum (fun p _=>rowBound p)
    _ = (Finset.univ.sum (fun p=>(fiber row p).card))*k := (Finset.sum_mul ..).symm
    _ = _ := by
      have partition := Finset.card_eq_sum_card_fiberwise (f:=row) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
      change (∑p : Fin z,(Finset.univ.filter (fun i=>row i=p)).card)*k=_
      rw [←partition,Finset.card_univ,Fintype.card_fin,Nat.mul_comm]

theorem groupsSmall {a : ℕ} (pos : 0<z) (p : Fin z) :
    (fiber (CoverPool.group (a:=a) pos) p).card≤a/z+1 := by
  let target := Finset.range (a/z+1)
  rw [show a/z+1=target.card from (Finset.card_range _).symm]
  apply Finset.card_le_card_of_injOn (fun i : Fin a=>i.val/z)
  · intro i _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  · intro i hi j hj eq
    change i.val/z=j.val/z at eq
    have a' := congrArg Fin.val (Finset.mem_filter.mp hi).2
    have b' := congrArg Fin.val (Finset.mem_filter.mp hj).2
    have rem : i.val%z=j.val%z := a'.trans b'.symm
    apply Fin.ext
    calc
      _ = i.val%z+z*(i.val/z) := (Nat.mod_add_div ..).symm
      _ = j.val%z+z*(j.val/z) := by rw [rem,eq]
      _ = _ := Nat.mod_add_div .. 

end Ssc.CoverCapacity


