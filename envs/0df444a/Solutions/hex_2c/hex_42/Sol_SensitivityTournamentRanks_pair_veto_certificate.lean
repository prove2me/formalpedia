-- Prove2me | solution 1 for SensitivityTournamentRanks.pair_veto_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T21:39:33.420331+00:00
-- url     : https://prove2.me/submissions/f8bece28-0709-41e6-8b95-641bf2bc4a5a

import Definitions.hex_6b.hex_45.Def_SensitivityTournamentRankRules
namespace SensitivityTournamentRanks
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type} [Fintype V]
omit [Fintype V] in
theorem agrees_sub {x y : Input V} {A B : Finset (Query V)} (H : agrees x y B) (sub : A ⊆ B) :
    agrees x y A := fun z hz => H z (sub hz)

def guardQueries (G : Gate V) (v : V) (R : Finset V) : Finset (Query V) :=
  R.image (fun w => (w,G.label v w,G.g))

theorem additional_guards (G : Gate V) (v : V) (x y : Input V) (R : Finset V)
    (sub : R ⊆ bad G x v) (h : agrees x y (guardQueries G v R)) : R ⊆ bad G y v := by
  classical
  intro w hw
  obtain ⟨adj,on⟩ := (Finset.mem_filter.mp (sub hw)).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj,?_⟩
  exact (h (w,G.label v w,G.g) (Finset.mem_image.mpr ⟨w,hw,rfl⟩)).mp on

theorem block_row (G : Gate V) (v : V) (x : Input V) (S : Finset V)
    (free : S ⊆ bad G x v) (off : ¬pass G x v) :
    ∃ C : Finset (Query V), C.card ≤ G.q+2-S.card ∧
      ∀ y, S ⊆ bad G y v → agrees x y C → ¬pass G y v := by
  classical
  let F := bad G x v
  have sub : S ⊆ F := free
  have sz := Finset.card_le_card sub
  by_cases rich : G.q < S.card
  · exact ⟨∅,by simp,fun y hy _ on => (not_lt_of_ge on.1) (rich.trans_le (Finset.card_le_card hy))⟩
  by_cases too : G.q < F.card
  · have enough : G.q+1-S.card ≤ (F \ S).card := by
      rw [Finset.card_sdiff_of_subset sub]
      omega
    obtain ⟨R,hR,len⟩ := Finset.exists_subset_card_eq enough
    have rd : Disjoint R S := Finset.disjoint_left.mpr (fun _ hr hs => (Finset.mem_sdiff.mp (hR hr)).2 hs)
    have rf : R ⊆ F := fun _ hr => (Finset.mem_sdiff.mp (hR hr)).1
    refine ⟨guardQueries G v R,Finset.card_image_le.trans (by omega),?_⟩
    intro y hs agree yes
    have hR' := additional_guards G v x y R rf agree
    have bound := Finset.card_le_card (Finset.union_subset hR' hs)
    rw [Finset.card_union_of_disjoint rd] at bound
    have := yes.1
    omega
  let R := F \ S
  let U := guardQueries G v R
  have uv : U.card ≤ F.card-S.card :=
    Finset.card_image_le.trans_eq (Finset.card_sdiff_of_subset sub)
  have preserve (y : Input V) (hs : S ⊆ bad G y v) (h : agrees x y U) : F.card ≤ (bad G y v).card := by
    apply Finset.card_le_card
    intro w hw
    by_cases ws : w ∈ S
    · exact hs ws
    · exact additional_guards G v x y R (Finset.sdiff_subset) h (Finset.mem_sdiff.mpr ⟨hw,ws⟩)
  have failed : ¬target G x v F.card := fun ht => off ⟨Nat.le_of_not_gt too,ht⟩
  by_cases allLo : ∀ c, G.lo F.card ≤ x v c
  · have none (c : Bool) : ¬G.hi F.card ≤ x v c := fun h => failed ⟨allLo,c,h⟩
    let T : Finset (Query V) := {(v,false,G.hi F.card),(v,true,G.hi F.card)}
    have length : T.card ≤ 2 := Finset.card_le_two
    refine ⟨U ∪ T,(Finset.card_union_le U T).trans (by omega),?_⟩
    intro y hs h on
    have more := preserve y hs (agrees_sub h Finset.subset_union_left)
    obtain ⟨c,hc⟩ := on.2.2
    apply none c
    apply (h (v,c,G.hi F.card) (Finset.mem_union_right _ (by cases c <;> simp [T]))).mpr
    exact (G.hi_mono more).trans hc
  · push Not at allLo
    obtain ⟨c,hc⟩ := allLo
    let z : Query V := (v,c,G.lo F.card)
    refine ⟨insert z U,(Finset.card_insert_le _ _).trans (by omega),?_⟩
    intro y hs h on
    have more := preserve y hs (agrees_sub h (Finset.subset_insert _ _))
    exact (not_le_of_gt hc) ((h z (Finset.mem_insert_self _ _)).mpr ((G.lo_mono more).trans (on.2.1 c)))
end
end SensitivityTournamentRanks
namespace SensitivityTournamentRanks.MonotoneGuard
open SensitivityTournamentRanks
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type} [Fintype V]
def pins (x : Input V) (R : Finset V) (extra : ℕ) : Finset (Query V) :=
  (R ×ˢ (Finset.univ : Finset Bool)).image (fun p => (p.1,p.2,x p.1 p.2+extra))

omit [Fintype V] in
theorem pin_bound (x : Input V) (R : Finset V) (extra : ℕ) : (pins x R extra).card ≤ 2*R.card := by
  calc
    _ ≤ (R ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = _ := by simp [Finset.card_product,Nat.mul_comm]

omit [Fintype V] in
theorem pin_member (x : Input V) (R : Finset V) (extra : ℕ) (w : V) (hw : w∈R) (b : Bool) :
    (w,b,x w b+extra)∈pins x R extra :=
  Finset.mem_image.mpr ⟨(w,b),Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,rfl⟩

end
end SensitivityTournamentRanks.MonotoneGuard
namespace SensitivityTournamentRanks.PairVeto
open SensitivityTournamentRanks
open SensitivityTournamentRanks.MonotoneGuard (pins pin_bound pin_member)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
variable {V : Type}

theorem mark_half (E : V → V → Prop)
    (orient : ∀ a b,a≠b → (E a b ↔ ¬E b a)) (A : Finset V) :
    ∃ M ⊆ A, 2*M.card≤A.card+1 ∧ ∀ v∈A,v∉M → ∃ w∈M,E v w := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases small : A.card≤1
    · exact ⟨A,Finset.Subset.rfl,by omega,fun v h hn => (hn h).elim⟩
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
    have choice : ∃ u∈A,∃ v∈A,u≠v ∧ E u v := by
      by_cases yes : E a b
      · exact ⟨a,ha,b,hb,ne,yes⟩
      · exact ⟨b,hb,a,ha,ne.symm,(orient b a ne.symm).mpr yes⟩
    obtain ⟨u,hu,v,hv,uv,e⟩ := choice
    let B := (A.erase u).erase v
    have vb : v ∈ A.erase u := Finset.mem_erase.mpr ⟨uv.symm,hv⟩
    have sub : B ⊂ A := (Finset.erase_ssubset vb).trans (Finset.erase_ssubset hu)
    obtain ⟨P,hP,len,cover⟩ := ih B sub
    have out : v∉P := fun hh => Finset.notMem_erase v _ (hP hh)
    refine ⟨insert v P,Finset.insert_subset hv (hP.trans sub.le),?_,?_⟩
    · have sz : B.card=A.card-1-1 := by simp only [B,Finset.card_erase_of_mem vb,Finset.card_erase_of_mem hu]
      rw [Finset.card_insert_of_notMem out]
      omega
    · intro x hx hmiss
      by_cases xeq : x=u
      · exact ⟨v,Finset.mem_insert_self _ _,xeq ▸ e⟩
      have nv : x≠v := fun eq => hmiss (eq ▸ Finset.mem_insert_self _ _)
      have bin : x∈B := Finset.mem_erase.mpr ⟨nv,Finset.mem_erase.mpr ⟨xeq,hx⟩⟩
      obtain ⟨w,hw,edge⟩ := cover x bin (fun h => hmiss (Finset.mem_insert_of_mem h))
      exact ⟨w,Finset.mem_insert_of_mem hw,edge⟩

theorem last_row (E : V → V → Prop) (orient : ∀ a b,a≠b → (E a b ↔ ¬E b a))
    (H M : Finset V) (cover : ∀ v∈H,v∉M → ∃ w∈M,E v w) :
    (H.filter (fun v => ∀ w∈M,¬E v w)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨hm,un⟩ := Finset.mem_filter.mp hu
  obtain ⟨hn,vn⟩ := Finset.mem_filter.mp hv
  have inside (a : V) (ha : a∈H) (off : ∀ w∈M,¬E a w) : a∈M := by
    by_contra miss
    obtain ⟨w,hw,h⟩ := cover a ha miss
    exact off w hw h
  by_contra ne
  exact un v (inside v hn vn) ((orient u v ne).mpr (vn u (inside u hm un)))

variable [Fintype V]
def pairPins (w : V) (h : ℕ) : Finset (Query V) := {(w,false,h),(w,true,h)}

omit [Fintype V] in
theorem keep_heavy {x y : Input V} {w : V} {h : ℕ} (agree : agrees x y (pairPins w h))
    (on : heavy h x w) : heavy h y w := by
  intro b
  exact (agree (w,b,h) (by cases b <;> simp [pairPins])).mp (on b)

theorem stop_row (G : Gate V) (h : ℕ) (x : Input V) (v : V) (off : ¬win G h x v) :
    ∃ U : Finset (Query V),U.card≤G.q+2 ∧ ∀ y,agrees x y U → ¬win G h y v := by
  classical
  by_cases blocked : ∃ w,G.arc v w ∧ heavy h x w
  · obtain ⟨w,e,on⟩ := blocked
    exact ⟨pairPins w h,Finset.card_le_two.trans (by omega),fun _ a yes => yes.2 w e (keep_heavy a on)⟩
  have old : ¬pass G x v := fun yes => off ⟨yes,fun w e on => blocked ⟨w,e,on⟩⟩
  obtain ⟨U,sz,keep⟩ := block_row G v x ∅ (Finset.empty_subset _) old
  exact ⟨U,by simpa using sz,fun y a yes => keep y (Finset.empty_subset _) a yes.1⟩

theorem reject (G : Gate V) (h : ℕ) (ht : h≤G.lo 0)
    (orient : ∀ a b,a≠b → (G.arc a b ↔ ¬G.arc b a)) (x : Input V)
    (off : ∀ v,¬win G h x v) :
    ∃ U : Finset (Query V),U.card≤Fintype.card V+G.q+3 ∧ ∀ y,agrees x y U → ∀ v,¬win G h y v := by
  classical
  let H := Finset.univ.filter (heavy h x)
  let W := Finset.univ \ H
  obtain ⟨M,hm,sz,cover⟩ := mark_half G.arc orient H
  let T := H.filter (fun v => ∀ w∈M,¬G.arc v w)
  have one : T.card≤1 := by
    convert last_row G.arc orient H M cover using 2 <;> ext w <;> simp [T]
  have ex (v : V) (hv : v∈W) : ∃ b,¬h≤x v b := by
    by_contra! all
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,all⟩)
  choose! pick hp using ex
  let O : Finset (Query V) := W.image (fun v => (v,pick v,h))
  let B := M.biUnion (fun w => pairPins w h)
  choose C hc keep using fun v => stop_row G h x v (off v)
  let D := T.biUnion C
  have bo : O.card≤W.card := Finset.card_image_le
  have bb : B.card≤M.card*2 := Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_le_two)
  have bd : D.card≤G.q+2 := (Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => hc v)).trans (by nlinarith only [Nat.mul_le_mul_right (G.q+2) one])
  have part : W.card+H.card = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  refine ⟨(O∪B)∪D,?_,?_⟩
  · have l := Finset.card_union_le O B
    have r := Finset.card_union_le (O∪B) D
    omega
  intro y agree v yes
  by_cases hv : v∈H
  · by_cases bad : ∃ w∈M,G.arc v w
    · obtain ⟨w,hw,e⟩ := bad
      have a : agrees x y (pairPins w h) := agrees_sub agree (fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,hw,hz⟩)))
      exact yes.2 w e (keep_heavy a (Finset.mem_filter.mp (hm hw)).2)
    · have vt : v∈T := Finset.mem_filter.mpr ⟨hv,fun w hw e => bad ⟨w,hw,e⟩⟩
      exact keep v y (agrees_sub agree (fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,vt,hz⟩))) yes
  · have vw : v∈W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
    have q : (v,pick v,h)∈O := Finset.mem_image.mpr ⟨v,vw,rfl⟩
    exact hp v vw ((agree _ (Finset.mem_union_left _ (Finset.mem_union_left _ q))).mpr
      ((ht.trans (G.lo_mono (Nat.zero_le _))).trans (yes.1.2.1 _)))

theorem accept (G : Gate V) (h : ℕ) (x : Input V) (v : V) (yes : win G h x v)
    (d : ℕ) (deg : (Finset.univ.filter (G.arc v)).card≤d) :
    ∃ U : Finset (Query V),U.card≤2*d+3 ∧ ∀ y,agrees x y U → win G h y v := by
  classical
  let A := Finset.univ.filter (G.arc v)
  let P := pins x A 1
  let t := (bad G x v).card
  obtain ⟨c,hc⟩ := yes.1.2.2
  let T : Finset (Query V) := {(v,false,G.lo t),(v,true,G.lo t),(v,c,G.hi t)}
  have a : P.card≤2*d := (pin_bound x A 1).trans (Nat.mul_le_mul_left _ deg)
  have b : T.card≤3 := Finset.card_le_three
  refine ⟨P∪T,(Finset.card_union_le P T).trans (Nat.add_le_add a b),?_⟩
  intro y agree
  have low (w : V) (e : G.arc v w) (s : Bool) : y w s ≤ x w s := by
    have ha : w∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    have z := agree _ (Finset.mem_union_left _ (pin_member x A 1 w ha s))
    change x w s+1≤x w s ↔ x w s+1≤y w s at z
    omega
  have sub : bad G y v ⊆ bad G x v := by
    intro w hw
    obtain ⟨e,on⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,on.trans (low w e _)⟩
  have le := Finset.card_le_card sub
  refine ⟨⟨le.trans yes.1.1,fun s => (G.lo_mono le).trans ?_,c,(G.hi_mono le).trans ?_⟩,?_⟩
  · exact (agree (v,s,G.lo t) (Finset.mem_union_right _ (by cases s <;> simp [T]))).mp (yes.1.2.1 s)
  · exact (agree (v,c,G.hi t) (Finset.mem_union_right _ (by simp [T]))).mp hc
  · intro w e ful
    exact yes.2 w e fun s => (ful s).trans (low w e s)

theorem certificate (G : Gate V) (h : ℕ) (ht : h≤G.lo 0)
    (orient : ∀ a b,a≠b → (G.arc a b ↔ ¬G.arc b a)) (d : ℕ)
    (deg : ∀ v,(Finset.univ.filter (G.arc v)).card≤d)
    (regular : 2*d+1≤Fintype.card V) (x : Input V) :
    ∃ U : Finset (Query V),U.card≤Fintype.card V+G.q+3 ∧
      ∀ y,agrees x y U → ((∃ v,win G h x v) ↔ ∃ v,win G h y v) := by
  classical
  by_cases yes : ∃ v,win G h x v
  · obtain ⟨v,hv⟩ := yes
    obtain ⟨U,sz,keep⟩ := accept G h x v hv d (deg v)
    exact ⟨U,sz.trans (by omega),fun y a => ⟨fun _ => ⟨v,keep y a⟩,fun _ => ⟨v,hv⟩⟩⟩
  · obtain ⟨U,sz,keep⟩ := reject G h ht orient x fun v hv => yes ⟨v,hv⟩
    exact ⟨U,sz,fun y a => ⟨fun e => (yes e).elim,fun ⟨v,hv⟩ => (keep y a v hv).elim⟩⟩

end
end SensitivityTournamentRanks.PairVeto

open SensitivityTournamentRanks SensitivityTournamentRanks.PairVeto
open scoped Classical

theorem solution  {V : Type} [Fintype V] (G : Gate V) (h : ℕ) (ht : h≤G.lo 0)
    (orient : ∀ a b,a≠b → (G.arc a b ↔ ¬G.arc b a)) (d : ℕ)
    (deg : ∀ v,(Finset.univ.filter (G.arc v)).card≤d)
    (regular : 2*d+1≤Fintype.card V) (x : Input V) :
    ∃ U : Finset (Query V),U.card≤Fintype.card V+G.q+3 ∧
      ∀ y,agrees x y U → ((∃ v,win G h x v) ↔ ∃ v,win G h y v) := by
  exact SensitivityTournamentRanks.PairVeto.certificate G h ht orient d deg regular x
