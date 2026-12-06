-- Prove2me | Definitions.hex_8e.hex_a5.Def_SscTourSelection
-- name    : SscTourSelection
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:01.616788+00:00
-- url     : https://prove2.me/theorems/8ea5eb96-83fa-544c-a190-db7519681115
-- title:
--   Packing the chosen triples
-- statement:
--   Relate bit assignments, rank decoding and group predicates to the sets of triples selected at every level.

import Definitions.hex_9f.hex_40.Def_SscTourGate
import Definitions.hex_bd.hex_03.Def_SscTourPart

namespace Ssc.TourSelection

open D1 WordCode WordFunction WordSelection SetMask TapeTask CoverQueryTask Segments GridPorts
open TourHierarchy TourPool TourFields TourGate TourWires

def label (k : List Bool) (i p q : ℕ) (j : Fin (sizeOf k i p q)) :=
  ((choices k i p q).orderEmbOfFin (sizeEq ..).symm j).val
def labels (k : List Bool) (i p q : ℕ) := (choices k i p q).image Fin.val
def codes {n : ℕ} (Z : Finset (Triple (Fin n))) := Z.image (fun t=>(index n t).val)
def wanted (k : List Bool) (i p q : ℕ) (A : Finset ℕ) := Finset.univ.filter (fun j=>label k i p q j∈A)
def actual (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p q : ℕ) := direct (TourFields.width k) p q (bits x p q)
def marked (k : List Bool) (A : ℕ→ℕ→List Bool) (i t : ℕ) :=
  let p := middle (n k) t%(z k)
  let q := finish (n k) t%(z k)
  picked k i p q (A p q) t
def projection (N : ℕ) (k : List Bool) (A : ℕ→ℕ→List Bool) (i : ℕ) :=
  (members (N*(N*N)) (marked k A i)).map (index N).symm.toEmbedding

theorem labelInj (k : List Bool) (i p q : ℕ) : Function.Injective (label k i p q) :=
  Fin.val_injective.comp ((choices k i p q).orderEmbOfFin (sizeEq ..).symm).injective

theorem listed (k : List Bool) (i p q t : ℕ) : t∈labels k i p q ↔ ∃j,label k i p q j=t := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj⟩ : ∃j,(choices k i p q).orderEmbOfFin (sizeEq ..).symm j=a :=
      (Finset.range_orderEmbOfFin (choices k i p q) (sizeEq ..).symm).ge ha
    exact ⟨j,congrArg Fin.val hj⟩
  · rintro ⟨j,rfl⟩;exact Finset.mem_image.mpr ⟨_,(choices k i p q).orderEmbOfFin_mem _ j,rfl⟩

theorem cardWanted (k : List Bool) (i p q : ℕ) (A : Finset ℕ) : (wanted k i p q A).card=(A∩labels k i p q).card := by
  have eq : (wanted k i p q A).image (label k i p q)=A∩labels k i p q := by
    ext t
    simp only [Finset.mem_image,wanted,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,listed]
    constructor
    · rintro ⟨j,inA,rfl⟩;exact ⟨inA,j,rfl⟩
    · rintro ⟨inA,j,rfl⟩;exact ⟨j,inA,rfl⟩
  exact (Finset.card_image_of_injective _ (labelInj ..)).symm.trans (congrArg Finset.card eq)

theorem code {n : ℕ} (Z : Finset (Triple (Fin n))) (j : Fin (n*(n*n))) :
    j.val∈codes Z ↔ (index n).symm j∈Z := by
  constructor
  · intro h;obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
    have restore := congrArg (index n).symm (Fin.ext eq : index n t=j)
    rw [Equiv.symm_apply_apply] at restore
    exact restore ▸ ht
  · intro h;exact Finset.mem_image.mpr ⟨_,h,congrArg Fin.val ((index n).apply_symm_apply j)⟩

theorem codeSize {n : ℕ} (Z : Finset (Triple (Fin n))) : (codes Z).card=Z.card :=
  Finset.card_image_of_injective _ (Fin.val_injective.comp (index n).injective)

theorem has {N : ℕ} (k : List Bool) (A : ℕ→ℕ→List Bool) (i : ℕ) (j : Fin (N*(N*N))) :
    (index N).symm j∈projection N k A i ↔ marked k A i j.val=true := by
  simp only [projection,Finset.mem_map,Equiv.toEmbedding_apply,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem cells {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (z p q : ℕ) (guess : List Bool) (j : Fin (vertices h*(vertices h*vertices h))) :
    j.val∈labels (key (vertices h) h z (TourReach.word E) guess) i p q ↔
      let t := (index _).symm j
      t.2.1.val%z=p ∧ t.2.2.val%z=q ∧ t∈domain E i := by
  let N := vertices h
  let k := key N h z (TourReach.word E) guess
  have val : j.val∈labels k i p q ↔ TourPool.flag N z h i p q (TourReach.word E) j.val=true := by
    constructor
    · intro hn;obtain ⟨v,hv,num⟩ := Finset.mem_image.mp hn
      have flag_ := (Finset.mem_filter.mp hv).2
      change TourFields.flag k i p q v.val=true at flag_
      rw [num] at flag_
      simpa only [TourFields.flag,k,nKey,zKey,hKey,dKey] using flag_
    · intro ht
      have vsize : TourFields.count k=N*(N*N) := by simp only [TourFields.count,k,nKey]
      let v : Fin (TourFields.count k) := j.cast vsize.symm
      refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      change TourFields.flag k i p q j.val=true
      simpa only [TourFields.flag,k,nKey,zKey,hKey,dKey] using ht
  exact val.trans ((show TourPool.flag N z h i p q (TourReach.word E) j.val=true ↔ j∈pool N z h i p q (TourReach.word E)
    from ⟨fun e=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,fun e=>(Finset.mem_filter.mp e).2⟩).trans (membership hi E z p q j))

theorem cut {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (z p q : ℕ) (w : List Bool)
    (Z : Finset (Triple (Fin (vertices h)))) (inDomain : Z⊆domain E i) :
    codes Z∩labels (key (vertices h) h z (TourReach.word E) w) i p q=codes (TourPart.bucket Z z p q) := by
  ext t
  constructor
  · intro he
    obtain ⟨inside,grp⟩ := Finset.mem_inter.mp he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp inside
    have g := (cells hi E z p q w (index _ u)).1 grp
    simp only [Equiv.symm_apply_apply] at g
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,g.1,g.2.1⟩,rfl⟩
  · intro he
    obtain ⟨u,inc,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu,gp,gq⟩ := Finset.mem_filter.mp inc
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,(cells hi E z p q w (index _ u)).2 (by simpa using And.intro gp (And.intro gq (inDomain hu)))⟩

theorem visible {N h : ℕ} (k : List Bool) (nEq : n k=N) (hEq : height k=h) (hz : 0<z k)
    (x : Fin (total (z k) (wire k))→Bool) (left : ∀p,leftGate k p.val (rowBits k x p)=true)
    (g : Fin (z k)) {i : ℕ} (hi : i≤h) : TourLocal.Represents (projection N k (actual k x) i) (z k) g.val (CoverMasks.row (allMasks k g.val (colBits k x g)) i) := by
  intro j touching
  have level : CoverMasks.row (allMasks k g.val (colBits k x g)) i=localMask k g.val i (colBits k x g) :=
    CoverGuess.readArray _ _ _ (by omega)
  let p : Fin (z k) := ⟨middle N j.val%(z k),Nat.mod_lt _ hz⟩
  let q : Fin (z k) := ⟨finish N j.val%(z k),Nat.mod_lt _ hz⟩
  have incident : p=g ∨ q=g := touching.imp Fin.ext Fin.ext
  have rd := rightReads k x left g p q incident
  have countEq : TourFields.count k=N*(N*N) := by simp [TourFields.count,nEq]
  rw [level,has,localMask,marked,nEq,countEq,created]
  change picked k i p.val q.val (incoming k g.val p.val q.val (colBits k x g)) j.val=true ↔
    picked k i p.val q.val (actual k x p.val q.val) j.val=true
  rw [rd];rfl

theorem rightIff {N h : ℕ} (k : List Bool) (nEq : n k=N) (hEq : height k=h) (hz : 0<z k)
    (x : Fin (total (z k) (wire k))→Bool) (left : ∀p,leftGate k p.val (rowBits k x p)=true) (g : Fin (z k)) :
    rightGate k g.val (colBits k x g)=true ↔ TourLocal.Local (projection N k (actual k x)) h (z k) g.val := by
  unfold rightGate
  rw [nEq,hEq]
  exact TourLocal.checkIff _ _ (fun i hi=>visible k nEq hEq hz x left g hi)

theorem unitLen (k : List Bool) (i p q : ℕ) (hi : i≤height k) (raw : List Bool) (len : raw.length=TourFields.width k p q) :
    (inner k i p q raw).length=unit k i p q := by
  have le_ := increasing (fun j=>unit k j p q) (show i+1≤height k+1 by omega)
  rw [next] at le_
  change offsetAt k i p q+unit k i p q≤TourFields.width k p q at le_
  simp only [inner,BlockDigits.slice,List.length_take,List.length_drop,len]
  exact Nat.min_eq_left (by omega)

theorem actualLen (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p q : ℕ) :
    (actual k x p q).length=TourFields.width k p q := by
  change ((bits (z:=z k) (f:=wire k) x p q).take (TourFields.width k p q)).length=_
  rw [List.length_take,bitsLength x p q]
  exact Nat.min_eq_left (Nat.le_add_right ..)

end Ssc.TourSelection


