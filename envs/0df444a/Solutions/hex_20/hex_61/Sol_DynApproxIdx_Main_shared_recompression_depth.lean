-- Prove2me | solution 1 for DynApproxIdx.Main.shared_recompression_depth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:51:53.424583+00:00
-- url     : https://prove2.me/submissions/f6303a51-6375-4670-9628-57eea7e2a99e

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression

open DynApproxIdx.Main

private abbrev spell (s : List ParseSymbol) := s.flatMap ParseSymbol.spell
private abbrev spellRuns (rs : List (ParseSymbol × ℕ)) :=
  rs.flatMap (fun p => (List.replicate p.2 p.1.spell).flatten)

private theorem runRows (s : List ParseSymbol) :
    ((parseRuns s).map Prod.fst).IsChain (· ≠ ·) ∧ (parseRuns s).length≤ s.length ∧
    spellRuns (parseRuns s)=spell s := by
  induction s with
  | nil => simp [parseRuns,spellRuns,spell]
  | cons x xs ih =>
    cases rr : parseRuns xs with
    | nil =>
      simp only [rr] at ih
      have emptySpell : spell xs=[] := ih.2.2.symm
      simp [parseRuns,rr,spellRuns,spell,show xs.flatMap ParseSymbol.spell=[] from emptySpell]
    | cons h rs =>
      obtain ⟨y,n⟩ := h
      rw [rr] at ih
      obtain ⟨adj,len,words⟩ := ih
      by_cases eq : x=y
      · subst y
        simp only [parseRuns,rr,if_true,List.map_cons,List.length_cons]
        refine ⟨adj,by simp at len; omega,?_⟩
        change (List.replicate (n+1) x.spell).flatten ++ spellRuns rs = x.spell ++ spell xs
        rw [←words]
        simp [List.replicate_succ,spellRuns,List.append_assoc]
      · simp only [parseRuns,rr,if_neg eq,List.map_cons,List.length_cons]
        refine ⟨List.isChain_cons_cons.mpr ⟨eq,adj⟩,by simp at len; omega,?_⟩
        change (List.replicate 1 x.spell).flatten ++ spellRuns ((y,n)::rs) = x.spell ++ spell xs
        rw [words]
        simp

private theorem run_properties (s : List ParseSymbol) :
    (runLevel s).IsChain (· ≠ ·) ∧ (runLevel s).length≤ s.length ∧ spell (runLevel s)=spell s := by
  obtain ⟨heads,len,words⟩ := runRows s
  refine ⟨?_,by simpa [runLevel] using len,?_⟩
  · rw [runLevel,List.isChain_map]
    rw [List.isChain_map] at heads
    exact heads.imp (fun {_ _} ne he => ne (ParseSymbol.power.inj he).1)
  · simpa [runLevel,spell,spellRuns,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using words

private def cuts (left : Finset ParseSymbol) : List ParseSymbol → ℕ
  | [] | [_] => 0
  | x::y::xs => (if x∈left ∧ y∉left then 1 else 0)+cuts left (y::xs)

private theorem skip (left : Finset ParseSymbol) {y : ParseSymbol} (hy : y∉left) (xs : List ParseSymbol) :
    cuts left (y::xs) = cuts left xs := by cases xs <;> simp [cuts,hy]

private theorem half_properties (left : Finset ParseSymbol) (s : List ParseSymbol) :
    spell (halfLevel left s) = spell s ∧ (halfLevel left s).length+cuts left s=s.length ∧
    (halfLevel left s=[] ↔ s=[]) := by
  induction s using halfLevel.induct left with
  | case1 => simp [halfLevel,cuts]
  | case2 x => simp [halfLevel,cuts]
  | case3 x y xs hit ih =>
    simp only [halfLevel,if_pos hit,List.flatMap_cons,ParseSymbol.spell,List.length_cons,cuts,
      skip left hit.2,List.cons_ne_nil,iff_self,and_true]
    refine ⟨?_,?_⟩
    · simpa [spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih.1
    · omega
  | case4 x y xs miss ih =>
    simp only [halfLevel,if_neg miss,List.length_cons,cuts,zero_add,List.cons_ne_nil,iff_self,and_true]
    refine ⟨?_,?_⟩
    · change x.spell++spell (halfLevel left (y::xs)) = x.spell++spell (y::xs)
      rw [ih.1]
    · have eq := ih.2.1
      simp only [List.length_cons] at eq ⊢
      omega

/-- Two distinct prescribed side choices occur in precisely one quarter of
the subsets of an arbitrary ambient alphabet. -/
private theorem quarter (D : Finset ParseSymbol) {x y : ParseSymbol}
    (hx : x∈D) (hy : y∈D) (hne : x≠y) :
    4*(D.powerset.filter (fun left => x∈left ∧ y∉left)).card = D.powerset.card := by
  classical
  let rest := (D.erase x).erase y
  have noX : x∉rest := by simp [rest]
  have noY : y∉rest := by simp [rest]
  have hD : D.card = rest.card+2 := by
    have H := Finset.card_erase_add_one hx
    have J := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm,hy⟩ : y∈D.erase x)
    change D.card = ((D.erase x).erase y).card+2
    omega
  have index : D.powerset.filter (fun left => x∈left ∧ y∉left) = rest.powerset.image (insert x) := by
    ext L
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_image]
    constructor
    · rintro ⟨sub,hasX,noY'⟩
      refine ⟨L.erase x,?_,Finset.insert_erase hasX⟩
      intro z hz
      obtain ⟨hZX,hL⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨fun eq => noY' (eq ▸ hL),Finset.mem_erase.mpr ⟨hZX,sub hL⟩⟩
    · rintro ⟨U,hU,rfl⟩
      have hU' := hU
      refine ⟨?_,Finset.mem_insert_self _ _,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hu
        · exact hx
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hU' hu)).2).2
      · intro hm
        rcases Finset.mem_insert.mp hm with he|hu
        · exact hne he.symm
        · exact noY (hU' hu)
  have inject : Set.InjOn (fun U : Finset ParseSymbol => insert x U) (↑rest.powerset) := by
    intro U hU V hV he
    have hu : x∉U := fun hm => noX (Finset.mem_powerset.mp hU hm)
    have hv : x∉V := fun hm => noX (Finset.mem_powerset.mp hV hm)
    simpa [Finset.erase_insert hu, Finset.erase_insert hv] using congrArg (fun L : Finset ParseSymbol => L.erase x) he
  rw [index,Finset.card_image_of_injOn inject,Finset.card_powerset,Finset.card_powerset,hD,pow_add]
  ring

private theorem cut_count (D : Finset ParseSymbol) (s : List ParseSymbol)
    (adj : s.IsChain (· ≠ ·)) (ambient : ∀ a∈s,a∈D) :
    4*(∑ left ∈ D.powerset,cuts left s)=(s.length-1)*D.powerset.card := by
  induction s with
  | nil => simp [cuts]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cuts]
    | cons y ys =>
      obtain ⟨hne,hys⟩ := List.isChain_cons_cons.mp adj
      have sub (a) (ha : a∈y::ys) := ambient a (List.mem_cons_of_mem _ ha)
      have restCount := ih hys sub
      have bit := quarter D (ambient x (by simp)) (sub y (by simp)) hne
      change 4*(∑ left ∈ D.powerset, ((if x∈left ∧ y∉left then 1 else 0)+cuts left (y::ys))) = _
      rw [Finset.sum_add_distrib,Nat.mul_add,Finset.sum_boole]
      simp only [Nat.cast_id] 
      rw [bit,restCount]
      simp only [List.length_cons,Nat.add_sub_cancel]
      ring

private theorem round_count (D : Finset ParseSymbol) (s : List ParseSymbol)
    (adj : s.IsChain (· ≠ ·)) (ambient : ∀ a∈s,a∈D) :
    4*(∑ left∈D.powerset, ((halfLevel left s).length-1))=3*(s.length-1)*D.powerset.card := by
  have hc := cut_count D s adj ambient
  have account (left : Finset ParseSymbol) :
      ((halfLevel left s).length-1)+cuts left s=s.length-1 := by
    obtain ⟨_,hl,hn⟩ := half_properties left s
    by_cases hem : s=[]
    · simp [hem,halfLevel,cuts]
    · have hpos : (halfLevel left s).length≠0 := by
        intro he; exact hem (hn.mp (List.length_eq_zero_iff.mp he))
      omega
  have hs : (∑ l∈D.powerset,((halfLevel l s).length-1)) + (∑ l∈D.powerset,cuts l s) =
      D.powerset.card*(s.length-1) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    exact fun l _ => account l
  have sim := congrArg (4*·) hs
  rw [Nat.mul_add,hc,Nat.mul_comm D.powerset.card] at sim
  rw [Nat.mul_assoc]
  omega

private theorem forest_count (D : Finset ParseSymbol) (f : ParseForest)
    (ambient : ∀ s∈f,∀ x∈runLevel s,x∈D) :
    4*(∑ l∈D.powerset,forestEdges (nextForest f l))≤ 3*forestEdges f*D.powerset.card := by
  induction f with
  | nil => simp [forestEdges,nextForest]
  | cons s f ih =>
    have tail := ih (fun y hy => ambient y (List.mem_cons_of_mem _ hy))
    obtain ⟨adj,len,_⟩ := run_properties s
    have head := round_count D (runLevel s) adj (ambient s (by simp))
    have cap : 3*((runLevel s).length-1)*D.powerset.card ≤ 3*(s.length-1)*D.powerset.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right len _))
    change 4*(∑ l∈D.powerset,(((halfLevel l (runLevel s)).length-1)+forestEdges (nextForest f l)))≤
      3*((s.length-1)+forestEdges f)*D.powerset.card
    rw [Finset.sum_add_distrib,Nat.mul_add,head,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add cap tail

private theorem spelling (f : ParseForest) (l : Finset ParseSymbol) :
    (nextForest f l).map (List.flatMap ParseSymbol.spell) = f.map (List.flatMap ParseSymbol.spell) := by
  induction f with
  | nil => rfl
  | cons s f ih =>
    change spell (halfLevel l (runLevel s)) :: _ = spell s :: _
    rw [(half_properties _ _).1,(run_properties _).2.2]
    exact congrArg (List.cons (spell s)) ih

theorem solution (f : ParseForest) (r : ℕ) :
    (∀ S : Finset ParseSymbol,
      (nextForest f S).map (List.flatMap ParseSymbol.spell) = f.map (List.flatMap ParseSymbol.spell)) ∧
    depthTail r f ≤ (3/4 : ℚ)^r * forestEdges f := by
  refine ⟨spelling f,?_⟩
  induction r generalizing f with
  | zero =>
    simp only [depthTail,pow_zero,one_mul]
    split <;> exact_mod_cast (by omega : _)
  | succ r ih =>
    let D := forestAlphabet f
    have ambient (s) (hs : s∈f) (x) (hx : x∈runLevel s) : x∈D :=
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨runLevel s,List.mem_map.mpr ⟨s,hs,rfl⟩,hx⟩)
    have hN := forest_count D f ambient
    have hQ : 4*(∑ l∈D.powerset,(forestEdges (nextForest f l) : ℚ)) ≤
        3*(forestEdges f : ℚ)*(D.powerset.card : ℚ) := by exact_mod_cast hN
    have poss : 0 < (D.powerset.card : ℚ) := by rw [Finset.card_powerset]; positivity
    change (∑ l∈D.powerset,depthTail r (nextForest f l)) / (D.powerset.card : ℚ) ≤ _
    apply (div_le_iff₀ poss).mpr
    calc
      _ ≤ ∑ l∈D.powerset,(3/4 : ℚ)^r * (forestEdges (nextForest f l) : ℚ) :=
        Finset.sum_le_sum (fun l _ => ih (nextForest f l))
      _ = (3/4 : ℚ)^r * (∑ l∈D.powerset,(forestEdges (nextForest f l) : ℚ)) := (Finset.mul_sum ..).symm
      _ ≤ (3/4 : ℚ)^(r+1)*forestEdges f * D.powerset.card := by
        have prod := mul_le_mul_of_nonneg_left hQ (show 0≤(3/4 : ℚ)^r by positivity)
        rw [pow_succ]
        nlinarith only [prod]
