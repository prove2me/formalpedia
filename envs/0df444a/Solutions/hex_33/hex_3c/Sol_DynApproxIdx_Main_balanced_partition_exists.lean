-- Prove2me | solution 1 for DynApproxIdx.Main.balanced_partition_exists
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:40:33.88238+00:00
-- url     : https://prove2.me/submissions/7afebae9-d441-484f-901a-b686b18b3dca

import Mathlib
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run
import Definitions.hex_db.hex_e1.Def_DynApproxIdx_Main_Oracle

open DynApproxIdx.Main DynBrooks

private abbrev Seg := ℕ × ℕ
private abbrev validSeg (m : ℕ) (I : Seg) := I.1 < I.2 ∧ I.2 ≤ m
private abbrev wt (f : ℕ → ℕ → ℕ) (I : Seg) := f I.1 I.2
private abbrev cells (I : Seg) := List.range' I.1 (I.2-I.1)
private abbrev cover (L : List Seg) := L.flatMap cells

/-- Binary search on a nonempty closed interval of candidate endpoints. -/
private def firstTrue (p : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | n+1 =>
    if lo < hi then
      let mid := (lo+hi)/2
      if p mid then firstTrue p lo mid n else firstTrue p (mid+1) hi n
    else lo

private theorem firstTrue_spec (p : ℕ → Bool) (lo hi n : ℕ) (hle : lo ≤ hi)
    (hlen : hi+1-lo ≤ 2^n) (hp : p hi=true)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → p a=true → p b=true) :
    let j := firstTrue p lo hi n
    lo ≤ j ∧ j ≤ hi ∧ p j=true ∧ ∀ x, lo ≤ x → x < j → p x=false := by
  induction n generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hlen
    have := (show lo=hi by omega)
    simp_all [firstTrue]
  | succ n ih =>
    simp only [firstTrue]
    split
    · rename_i h
      let mid := (lo+hi)/2
      have hmid : lo ≤ mid ∧ mid < hi := by dsimp [mid];omega
      rw [pow_succ] at hlen
      by_cases good : p mid=true
      · rw [if_pos good]
        obtain ⟨hl,hr,hit,least⟩ := ih lo mid hmid.1 (by dsimp [mid]; omega) good
          (by intro a b ha hab hb;exact mono a b ha hab (by omega))
        exact ⟨hl,hr.trans hmid.2.le,hit,least⟩
      · rw [if_neg good]
        obtain ⟨hl,hr,hit,least⟩ := ih (mid+1) hi hmid.2 (by dsimp [mid];omega) hp
          (by intro a b ha hab hb;exact mono a b (by omega) hab hb)
        refine ⟨hmid.1.trans ((Nat.le_succ mid).trans hl),hr,hit,?_⟩
        intro x hx hx'
        by_cases H : x ≤ mid
        · apply Bool.eq_false_iff.mpr
          intro hpx; exact good (mono x mid hx H hmid.2.le hpx)
        · exact least x (by omega) hx'
    · rename_i h
      have : lo=hi := by omega
      simp_all

private def pivot (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) :=
  firstTrue (fun j => decide (wt f I ≤ f I.1 j)) (I.1+1) I.2 (Nat.clog 2 m)

private theorem pivot_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    I.1 < pivot m f I ∧ pivot m f I ≤ I.2 ∧ f I.1 (pivot m f I) = wt f I ∧
    ∀ x, I.1 < x → x < pivot m f I → f I.1 x < wt f I := by
  have powBound : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have N := H.2.2.2.1
  obtain ⟨hl,hr,hf,least⟩ := firstTrue_spec (fun j => decide (wt f I ≤ f I.1 j)) (I.1+1) I.2
    (Nat.clog 2 m) V.1 (by omega) (by simp) (by
      intro a b ha hab hb
      simp only [decide_eq_true_eq]
      exact fun he => he.trans (N I.1 a I.1 b le_rfl (by omega) hab (hb.trans V.2)))
  change I.1+1 ≤ pivot m f I at hl
  change pivot m f I ≤ I.2 at hr
  have high : wt f I ≤ f I.1 (pivot m f I) := of_decide_eq_true hf
  refine ⟨hl,hr,le_antisymm (N _ _ _ _ le_rfl hl hr V.2) high,?_⟩
  intro x hx hx'
  exact lt_of_not_ge (of_decide_eq_false (least x hx hx'))

private def canSplit (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : Prop :=
  pivot m f I < I.2 ∧ f (pivot m f I) I.2 = wt f I
private instance (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : Decidable (canSplit m f I) := inferInstanceAs (Decidable (_ ∧ _))

private theorem first_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) :
    ¬canSplit m f (I.1,pivot m f I) := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have V' : validSeg m (I.1,pivot m f I) := ⟨hl,hr.trans V.2⟩
  obtain ⟨hl',hr',hf',_⟩ := pivot_spec H (I.1,pivot m f I) V'
  rintro ⟨Hlt,_⟩
  have loo := least _ hl' Hlt
  change f I.1 (pivot m f (I.1,pivot m f I))=f I.1 (pivot m f I) at hf'
  omega

private theorem cells_split (a c b : ℕ) (h1 : a ≤ c) (h2 : c ≤ b) :
    cells (a,c) ++ cells (c,b) = cells (a,b) := by
  change List.range' a (c-a) ++ List.range' c (b-c)=List.range' a (b-a)
  have he : a+1*(c-a)=c := by omega
  have hl : (c-a)+(b-c)=b-a := by omega
  simpa only [he,hl] using (List.range'_append (s:=a) (m:=c-a) (n:=b-c) (step:=1))

private def keepPiece (a b : ℕ) : List Seg := if a < b then [(a,b)] else []
private def smaller (m : ℕ) (f : ℕ → ℕ → ℕ) (I : Seg) : List Seg :=
  let p := pivot m f I
  keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2

private theorem keep_cells (a b : ℕ) : cover (keepPiece a b)=cells (a,b) := by
  by_cases h : a < b
  · simp [cover,keepPiece,cells,h]
  · simp [cover,keepPiece,cells,h,show b-a=0 by omega]

private theorem smaller_spec {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : 0 < wt f I) (hs : ¬canSplit m f I) :
    (∀ x∈smaller m f I, validSeg m x ∧ wt f x < wt f I) ∧
      (smaller m f I).length ≤ 3 ∧ cover (smaller m f I)=cells I := by
  let p := pivot m f I
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  change I.1 < p at hl; change p ≤ I.2 at hr
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change x∈keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2 at hx
    rcases List.mem_append.mp hx with hx|hx
    · rcases List.mem_append.mp hx with hx|hx
      · unfold keepPiece at hx
        split at hx
        · rename_i h; obtain rfl := List.mem_singleton.mp hx
          exact ⟨⟨h,by omega⟩,least _ h (by omega)⟩
        · simp at hx
      · obtain rfl := List.mem_singleton.mp hx
        have h1 : p-1 < m := by omega
        have hz := H.2.2.2.2.2 (p-1) h1
        rw [show p-1+1=p by omega] at hz
        exact ⟨⟨by omega,hr.trans V.2⟩,by change f (p-1) p < wt f I; rwa [hz]⟩
    · unfold keepPiece at hx
      split at hx
      · rename_i h; obtain rfl := List.mem_singleton.mp hx
        have upper := H.2.2.2.1 p I.2 I.1 I.2 hl.le h le_rfl V.2
        have ne : f p I.2 ≠ wt f I := fun he => hs ⟨h,he⟩
        exact ⟨⟨h,V.2⟩,lt_of_le_of_ne upper ne⟩
      · simp at hx
  · simp only [smaller,List.length_append,List.length_singleton]
    unfold keepPiece; split <;> split <;> simp
  · change cover (keepPiece I.1 (p-1) ++ [(p-1,p)] ++ keepPiece p I.2)=cells I
    simp only [cover,List.flatMap_append,List.flatMap_singleton,keep_cells]
    rw [cells_split _ _ _ (by omega) (by omega),cells_split _ _ _ hl.le hr]

private theorem zero_stable {k m lam : ℕ} {f : ℕ → ℕ → ℕ} (H : IsBMRDInput k m lam f)
    (I : Seg) (V : validSeg m I) (hw : wt f I=0) (hs : ¬canSplit m f I) :
    I.2=I.1+1 := by
  obtain ⟨hl,hr,hf,least⟩ := pivot_spec H I V
  have he : pivot m f I=I.1+1 := by
    by_contra hn
    have hh := least (I.1+1) (by omega) (by omega)
    omega
  by_contra h
  have hlt : pivot m f I < I.2 := by omega
  have hsmall := H.2.2.2.1 (pivot m f I) I.2 I.1 I.2 hl.le hlt le_rfl V.2
  exact hs ⟨hlt,by change f (pivot m f I) I.2=f I.1 I.2;change f I.1 I.2=0 at hw;omega⟩
private abbrev high (m : ℕ) (f : ℕ→ℕ→ℕ) (w : ℕ) (I : Seg) := validSeg m I ∧ wt f I=w

private theorem grow {k m lam : ℕ} {f : ℕ→ℕ→ℕ} (H : IsBMRDInput k m lam f) (w : ℕ)
    (todo held : List Seg) (fuel : ℕ) (budget : k < fuel+held.length)
    (htodo : ∀ i∈todo, high m f w i) (hheld : ∀ i∈held, high m f w i ∧ ¬canSplit m f i) :
    ∃ L : List Seg, (∀ i∈L, high m f w i) ∧ (cover L).Perm (cover (todo++held)) ∧
      L.length ≤ max (todo.length+held.length) (k+1) ∧
      (L.length ≤ k → ∀ i∈L, ¬canSplit m f i) := by
  have early (big : k < todo.length+held.length) : ∃ L : List Seg, (∀ i∈L, high m f w i) ∧
      (cover L).Perm (cover (todo++held)) ∧ L.length ≤ max (todo.length+held.length) (k+1) ∧
      (L.length ≤ k → ∀ i∈L, ¬canSplit m f i) := by
    refine ⟨todo++held,?_,.refl _,by simp,by simp only [List.length_append];omega⟩
    intro i hi; rcases List.mem_append.mp hi with h|h
    · exact htodo i h
    · exact (hheld i h).1
  by_cases big : k < todo.length+held.length
  · exact early big
  cases fuel with
  | zero => omega
  | succ n =>
    cases todo with
    | nil => exact ⟨held,fun i hi => (hheld i hi).1,by simp,by simp,fun _ i hi => (hheld i hi).2⟩
    | cons I todo =>
      have hv := htodo I (by simp)
      have ht : ∀ i∈todo, high m f w i := fun i h => htodo i (by simp [h])
      let p := pivot m f I
      obtain ⟨hl,hr,hf,_⟩ := pivot_spec H I hv.1
      by_cases split : canSplit m f I
      · let a : Seg := (I.1,p)
        let b : Seg := (p,I.2)
        have ha : high m f w a := ⟨⟨hl,hr.trans hv.1.2⟩,hf.trans hv.2⟩
        have hb : high m f w b := ⟨⟨split.1,hv.1.2⟩,split.2.trans hv.2⟩
        obtain ⟨L,hh,hcov,hlen,stable⟩ := grow H w (b::todo) (a::held) n (by simp;omega)
          (by simpa only [List.forall_mem_cons] using And.intro hb ht)
          (by simpa only [List.forall_mem_cons] using And.intro (And.intro ha (first_stable H I hv.1)) hheld)
        refine ⟨L,hh,hcov.trans ?_,?_,stable⟩
        · have hs : cells a ++ cells b=cells I := cells_split _ _ _ hl.le hr
          have pm : ((b::todo)++a::held).Perm (a::b::todo++held) := by
            simpa [List.append_assoc] using (List.perm_middle (a:=a) (l₁:=b::todo) (l₂:=held))
          have hperm := pm.flatMap_right cells
          simp only [cover,List.flatMap_cons,List.flatMap_append,List.cons_append] at hperm ⊢
          simpa only [←hs,List.append_assoc] using hperm
        · simp only [List.length_cons] at big hlen ⊢;omega
      · obtain ⟨L,hh,hcov,hlen,stable⟩ := grow H w todo (I::held) n (by simp;omega) ht
          (by simpa only [List.forall_mem_cons] using And.intro (And.intro hv split) hheld)
        refine ⟨L,hh,hcov.trans ?_,?_,stable⟩
        · exact (List.perm_middle (a:=I) (l₁:=todo) (l₂:=held)).flatMap_right cells
        · simp only [List.length_cons] at hlen ⊢;omega
termination_by fuel
private theorem lowered {k m lam : ℕ} {f : ℕ→ℕ→ℕ} (H : IsBMRDInput k m lam f) (w : ℕ)
    (F : List Seg) (hF : ∀ i∈F, high m f (w+1) i ∧ ¬canSplit m f i) :
    let A := F.flatMap (smaller m f)
    (∀ i∈A, validSeg m i ∧ wt f i ≤ w) ∧ cover A=cover F ∧ A.length ≤ 3*F.length := by
  induction F with
  | nil => simp [cover]
  | cons i F ih =>
    obtain ⟨hh,hn⟩ := hF i (by simp)
    obtain ⟨h1,h2,h3⟩ := smaller_spec H i hh.1 (by rw [hh.2];omega) hn
    obtain ⟨t1,t2,t3⟩ := ih (fun j hj => hF j (by simp [hj]))
    simp only [List.flatMap_cons]
    refine ⟨?_,?_,?_⟩
    · intro a ha; rcases List.mem_append.mp ha with hx|hx
      · obtain ⟨v,hv⟩ := h1 a hx;exact ⟨v,by rw [hh.2] at hv;omega⟩
      · exact t1 a hx
    · exact (List.flatMap_append ..).trans (congrArg₂ List.append h3 t2)
    · simp only [List.length_append,List.length_cons];omega

private theorem finish_partition {k m : ℕ} (f : ℕ→ℕ→ℕ) (w : ℕ) (F R : List Seg)
    (hF : ∀ i∈F, high m f w i) (hR : ∀ i∈R, validSeg m i ∧ wt f i < w)
    (hlen : k < F.length) (hcover : (cover (F++R)).Perm (List.range m)) :
    ∃ L, IsBMRDOutput k m f L w ∧ L.length=F.length+R.length := by
  let le := fun (a b : Seg) => decide (wt f b ≤ wt f a)
  let S := R.mergeSort le
  have pm : S.Perm R := List.mergeSort_perm .. 
  have ord : S.Pairwise (fun a b => wt f b ≤ wt f a) := by
    have H := List.pairwise_mergeSort (le:=le) (by intro a b c; simp [le];omega)
      (by intro a b; simp [le];omega) R
    exact H.imp (fun h => of_decide_eq_true h)
  have fpair : F.Pairwise (fun a b => wt f b ≤ wt f a) :=
    List.pairwise_of_forall_mem_list (fun a ha b hb => by rw [(hF a ha).2,(hF b hb).2])
  refine ⟨F++S,⟨⟨?_,?_⟩,by simp;omega,?_,?_⟩,by simp [pm.length_eq]⟩
  · intro a ha;rcases List.mem_append.mp ha with h|h
    · exact (hF _ h).1
    · exact (hR _ (pm.mem_iff.mp h)).1
  · exact ((List.Perm.append_left F pm).flatMap_right cells).trans hcover
  · intro i hi
    have h : i<F.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left h,List.getElem?_eq_getElem h] using
      (hF F[i] (List.getElem_mem ..)).2
  · apply List.Pairwise.isChain
    exact List.pairwise_append.mpr ⟨fpair,ord,fun a ha b hb => by
      change wt f b ≤ wt f a; rw [(hF a ha).2];exact (hR _ (pm.mem_iff.mp hb)).2.le⟩

private theorem levels {k m lam : ℕ} {f : ℕ→ℕ→ℕ} (H : IsBMRDInput k m lam f) (w : ℕ)
    (L : List Seg) (hv : ∀ a∈L, validSeg m a ∧ wt f a ≤ w)
    (hc : (cover L).Perm (List.range m)) :
    ∃ A v, IsBMRDOutput k m f A v ∧ A.length ≤ L.length+3*k*w+k := by
  let T := L.filter (fun a => decide (wt f a=w))
  let R := L.filter (fun a => !decide (wt f a=w))
  have pm : (T++R).Perm L := List.filter_append_perm _ _
  have ltlen := pm.length_eq
  rw [List.length_append] at ltlen
  have hT : ∀ i∈T, high m f w i := by
    intro i hi;obtain ⟨hh,eq⟩ := List.mem_filter.mp hi
    exact ⟨(hv i hh).1,of_decide_eq_true eq⟩
  have hR : ∀ i∈R, validSeg m i ∧ wt f i < w := by
    intro i hi; obtain ⟨hh,eq⟩ := List.mem_filter.mp hi
    have hn : wt f i≠w := by simpa using eq
    exact ⟨(hv i hh).1,lt_of_le_of_ne (hv i hh).2 hn⟩
  obtain ⟨F,hF,pc,blen,stable⟩ := grow H w T [] (k+1) (by simp) hT (by simp)
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at pc blen
  have cov : (cover (F++R)).Perm (List.range m) := by
    apply List.Perm.trans _ ((pm.flatMap_right cells).trans hc)
    simp only [cover,List.flatMap_append];exact pc.append_right _
  have inc : F.length ≤ T.length+k := by
    by_cases hz : T=[]
    · have hzero := pc.length_eq;rw [hz] at hzero
      have empty : F=[] := by
        cases F with
        | nil => rfl
        | cons i rest =>
          have v := (hF i (by simp)).1.1
          simp [cover,cells] at hzero;omega
      simp [empty]
    · have := List.length_pos_iff.mpr hz;omega
  by_cases big : k<F.length
  · obtain ⟨A,hA,hsize⟩ := finish_partition f w F R hF hR big cov
    exact ⟨A,w,hA,by omega⟩
  · have st := stable (by omega)
    cases w with
    | zero =>
      have hr : R=[] := by by_contra hn; obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil R hn;have := (hR i hi).2;omega
      have hsum (A : List Seg) (hA : ∀ i∈A, i.2=i.1+1) : (cover A).length=A.length := by
        induction A with
        | nil => rfl
        | cons i A ih =>
          have eq := hA i (by simp)
          have hh := ih (fun j hj => hA j (by simp [hj]))
          change (cells i ++ cover A).length = A.length+1
          simp only [List.length_append,cells,List.length_range',eq,hh];omega
      have flen := hsum F (fun i hi => zero_stable H i (hF i hi).1 (hF i hi).2 (st i hi))
      have plen := cov.length_eq; simp only [hr,List.append_nil,List.length_range] at plen
      have := H.2.1;omega
    | succ w =>
      obtain ⟨hA,hcov,hsize⟩ := lowered H w F (fun i hi => ⟨hF i hi,st i hi⟩)
      let A := F.flatMap (smaller m f)
      have good : ∀ i∈A++R, validSeg m i ∧ wt f i ≤ w := by
        intro i hi;rcases List.mem_append.mp hi with h|h
        · exact hA i h
        · exact ⟨(hR i h).1,Nat.le_of_lt_succ (hR i h).2⟩
      have cA : (cover (A++R)).Perm (List.range m) := by
        simpa only [cover,List.flatMap_append,hcov,A] using cov
      obtain ⟨out,v,hout,hl⟩ := levels H w (A++R) good cA
      refine ⟨out,v,hout,?_⟩
      simp only [List.length_append] at hl
      change A.length ≤ 3*F.length at hsize
      rw [Nat.mul_succ];omega
termination_by w
theorem solution (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) :
    ∃ I v, IsBMRDOutput k m f I v ∧ I.length ≤ 5*k*lam := by
  have hk := H.1
  have hm := H.2.1
  have hl := H.2.2.1
  let init : List Seg := [(0,m)]
  obtain ⟨A,v,ans,hsize⟩ := levels H lam init (by
    simp only [init,List.mem_singleton,forall_eq]
    exact ⟨⟨by omega,le_rfl⟩,H.2.2.2.2.1 0 m (by omega) le_rfl⟩) (by simp [init,cover,cells,List.range_eq_range'])
  have cap := Nat.mul_le_mul_left k hl
  have hh : init.length=1 := rfl
  rw [hh,Nat.mul_assoc] at hsize
  refine ⟨A,v,ans,?_⟩
  rw [Nat.mul_assoc];omega
