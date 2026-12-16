-- Prove2me | solution 1 for P01ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:54:06.904805+00:00
-- url     : https://prove2.me/submissions/500e7442-e132-4c07-b64a-7fb1fe2b5bef

module
public import Definitions.hex_ed.hex_68.Def_P01AResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 700000
open Finset Classical MixedBlocks
namespace MixedBlocks
noncomputable section
variable {X : Type} {I A B : Set (Signal X)} {m n : ℕ}

private theorem par (p : Build I n A) (q : Build I m B) : Build I (n+m) (A ∪ B) :=
  p.seq (q.weaken Set.subset_union_left le_rfl (Set.Subset.refl _))

private theorem connect (p : Build I n A) (q : Build (I ∪ A) m B) : Build I (n+m) B :=
  (p.seq q).weaken (Set.Subset.refl _) le_rfl Set.subset_union_right

private theorem many {ι : Type} (s : Finset ι) (f : ι → Set (Signal X)) (c : ι → ℕ)
    (h : ∀ i ∈ s, Build I (c i) (f i)) :
    Build I (∑ i ∈ s, c i) {g | ∃ i ∈ s, g ∈ f i} := by
  induction s using Finset.induction_on with
  | empty => exact .wires (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine (par (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))).weaken
      (Set.Subset.refl _) le_rfl ?_
    rintro g ⟨j,hj,gj⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl gj
    · exact Or.inr ⟨j,hj,gj⟩

private theorem oneGate {P a b c : Signal X} (g : Prop → Prop → Prop → Prop)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (e : ∀ x, P x ↔ g (a x) (b x) (c x)) :
    Build I 1 {P} := by
  have h : P = gate g a b c := funext fun x => propext (e x)
  rw [h]; exact .single g ha hb hc

private def bit (p : Prop) : ℕ := if p then 1 else 0
private def wt (l : List (Signal X)) (x : X) : ℕ := (l.map fun a => bit (a x)).sum
private def lines (l : List (Signal X)) : Set (Signal X) := {a | a ∈ l}
private def ct (I : Set (Signal X)) := (fun _ => True) ∈ I ∧ (fun _ => False) ∈ I
private theorem moreCt (h : ct I) (A) : ct (I ∪ A) := ⟨Or.inl h.1,Or.inl h.2⟩

private theorem carry (l : List (Signal X)) (h : lines l ⊆ I) (hc : ct I) :
    ∃ (a : Signal X) (q : List (Signal X)), q.length = l.length / 2 ∧
      (∀ x, wt l x = bit (a x) + 2 * wt q x) ∧ Build I l.length (insert a (lines q)) := by
  match l with
  | [] =>
    exact ⟨fun _ => False,[],by simp,by simp [wt,bit], .wires (by simpa [lines] using hc.2)⟩
  | [a] =>
    exact ⟨a,[],by simp,by simp [wt],.wires (by simpa [lines] using h)⟩
  | a::b::t =>
    obtain ⟨c,q,lq,eq,pg⟩ := carry t (fun p hp => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) hc
    let add := fun u v w => bit u + bit v + bit w
    let low := fun u v w => add u v w % 2 = 1
    let high := fun u v w => 2 ≤ add u v w
    let J := I ∪ insert c (lines q)
    have ha : a ∈ J := Or.inl (h (by simp [lines]))
    have hb : b ∈ J := Or.inl (h (by simp [lines]))
    have hcg : c ∈ J := Or.inr (Set.mem_insert ..)
    refine ⟨gate low a b c,gate high a b c::q,by simp; omega,?_,?_⟩
    · intro x
      change wt (a::b::t) x = _
      have ht := eq x
      simp only [wt,List.map_cons,List.sum_cons,gate] at ht ⊢
      rw [ht]
      by_cases h1 : a x <;> by_cases h2 : b x <;> by_cases h3 : c x <;>
        simp [bit,low,high,add,h1,h2,h3] <;> omega
    · refine (pg.seq (par (.single low ha hb hcg) (.single high ha hb hcg))).weaken
        (Set.Subset.refl _) (by simp) ?_
      intro g hh
      rcases hh with he|hs
      · exact Or.inr (Or.inl he)
      rcases List.mem_cons.mp hs with he|ht
      · exact Or.inr (Or.inr he)
      · exact Or.inl (Or.inr ht)
termination_by l.length

private def tests (l : List (Signal X)) : Set (Signal X) :=
  {p | ∃ k ≤ l.length, p = fun x => wt l x = k}

private theorem decode {I : Set (Signal X)} (l : List (Signal X)) (h : lines l ⊆ I) (hc : ct I) :
    Build I (6*l.length) (tests l) := by
  by_cases hl : l.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hl
    exact .wires (by simpa [tests,wt] using hc.1)
  obtain ⟨a,q,lq,eq,pg⟩ := carry l h hc
  let J := I ∪ insert a (lines q)
  have sub : lines q ⊆ J := fun _ hf => Or.inr (Or.inr hf)
  have recd := decode q sub (moreCt hc _)
  let K := J ∪ tests q
  let out := fun k : ℕ => ({fun x => wt l x = k} : Set (Signal X))
  have make : ∀ k ∈ range (l.length+1), Build K 1 (out k) := by
    intro k hk
    simp only [mem_range] at hk
    have hp : a ∈ K := Or.inl (Or.inr (Set.mem_insert ..))
    have hq : (fun x => wt q x = k/2) ∈ K := Or.inr ⟨k/2,by omega,rfl⟩
    refine oneGate (fun u v _ => bit u = k%2 ∧ v) hp hq hp ?_
    intro x
    rw [eq x]
    have hh : bit (a x) ≤ 1 := by unfold bit; split <;> omega
    omega
  refine (connect pg (connect recd (many _ out (fun _ => 1) make))).weaken
    (Set.Subset.refl _) (by simp; omega) ?_
  rintro g ⟨k,hk,hg⟩
  exact ⟨k,mem_range.mpr (by omega),hg⟩
termination_by l.length
decreasing_by omega

variable {b s r : ℕ} {d : Sizes b} {u : Sizes s}
private def arr (p : X → Word d) (i : Fin b) : List (Signal X) :=
  List.ofFn fun j : Fin (d i) => fun x => j ∈ p x i

private theorem countArr (p : X → Word d) (i : Fin b) (x : X) :
    wt (arr p i) x = weights (p x) i := by
  simp only [arr,wt,List.map_ofFn,List.sum_ofFn,weights,Function.comp_apply]
  calc
    _ = ∑ j, if j ∈ p x i then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases h : j ∈ p x i <;> simp [bit,h]
    _ = (p x i).card := by rw [sum_ite_mem]; simp

private def eqW (p : X → Word d) : Set (Signal X) :=
  {f | ∃ i k, k ≤ d i ∧ f = fun x => weights (p x) i = k}

private theorem allWeights (p : X → Word d) (h : wires p ⊆ I) (hc : ct I) :
    Build I (6*∑ i, d i) (eqW p) := by
  have f : ∀ i ∈ univ, Build I (6*d i) (tests (arr p i)) := by
    intro i _
    have key : lines (arr p i) ⊆ I := by
      intro g hg
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hg
      exact h ⟨i,j,hj.symm⟩
    simpa [arr] using decode _ key hc
  refine (many univ (fun i => tests (arr p i)) (fun i => 6*d i) f).weaken
    (Set.Subset.refl _) (by rw [Finset.mul_sum]) ?_
  rintro g ⟨i,k,hk,rfl⟩
  exact ⟨i,mem_univ _,k,by simpa [arr] using hk,by simp [countArr]⟩

private def minor (n w : ℕ) := min w (n-w)
private def tally (sel : Bool) (n w : ℕ) := if sel then minor n w else 0
private def prodSet (d : Sizes b) (S : Finset (Fin b)) : Finset (Sizes b) :=
  Fintype.piFinset (fun i => if i ∈ S then range (d i+1) else {0})
private def good (d : Sizes b) (sel : Bool) (L : ℕ) (S : Finset (Fin b)) :=
  (prodSet d S).filter fun w => (∑ i ∈ S, tally sel (d i) (w i)) ≤ L
private def testS (p : X → Word d) (S : Finset (Fin b)) (w : Sizes b) : Signal X :=
  fun x => ∀ i ∈ S, weights (p x) i = w i
private def decS (p : X → Word d) (sel : Bool) (L : ℕ) (S : Finset (Fin b)) :=
  {f | ∃ w ∈ good d sel L S, f = testS p S w}

private theorem memGood {sel : Bool} {L : ℕ} {S : Finset (Fin b)} {w : Sizes b} :
    w ∈ good d sel L S ↔ (∀ i ∈ S, w i ≤ d i) ∧ (∀ i ∉ S, w i = 0) ∧
      (∑ i ∈ S, tally sel (d i) (w i)) ≤ L := by
  simp only [good,prodSet,mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨fun i hi => by simpa [hi,Nat.lt_succ_iff] using h i,fun i hi => by simpa [hi] using h i,t⟩
  · rintro ⟨h,g,t⟩
    exact ⟨fun i => by
      by_cases hi : i ∈ S
      · simpa [hi,Nat.lt_succ_iff] using h i hi
      simpa [hi] using g i hi,t⟩

private theorem grow (hd : ∀ i, 0 < d i) (sel : Bool) (L : ℕ) {S : Finset (Fin b)}
    {i : Fin b} (hi : i ∉ S) :
    2 * (good d sel L S).card ≤ (good d sel L (insert i S)).card := by
  let ext := fun z : Sizes b × Bool => Function.update z.1 i (if z.2 then d i else 0)
  let A := good d sel L S ×ˢ (@univ Bool _)
  have sub : ∀ z ∈ A, ext z ∈ good d sel L (insert i S) := by
    rintro ⟨w,a⟩ hz
    obtain ⟨h,zero,hc⟩ := memGood.mp (mem_product.mp hz).1
    have other : ∀ j ∈ S, ext (w,a) j = w j := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ext,ne]
    refine memGood.mpr ⟨?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · cases a <;> simp [ext]
      rw [other j hj]; exact h _ hj
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simpa [ext,hj.1] using zero j hj.2
    · rw [sum_insert hi]
      have eq : tally sel (d i) (ext (w,a) i) = 0 := by cases a <;> cases sel <;> simp [tally,minor,ext]
      rw [eq,zero_add]
      exact le_trans (le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [other j hj]))) hc
  have inj : Set.InjOn ext ↑A := by
    rintro ⟨v,a⟩ hv ⟨w,c⟩ hw eq
    obtain ⟨_,v0,_⟩ := memGood.mp (mem_product.mp hv).1
    obtain ⟨_,w0,_⟩ := memGood.mp (mem_product.mp hw).1
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · subst j; exact (v0 _ hi).trans (w0 _ hi).symm
      simpa [ext,hj] using congrFun eq j
    · have ei := congrFun eq i
      have pos := hd i
      cases a <;> cases c <;> simp [ext,Ne.symm (Nat.ne_of_gt pos),Nat.ne_of_gt pos] at ei ⊢
  have le : A.card ≤ (good d sel L (insert i S)).card := Finset.card_le_card_of_injOn ext sub inj
  simpa [A,card_product,mul_comm] using le

private theorem joint (p : X → Word d) (hd : ∀ i, 0 < d i) (sel : Bool) (L : ℕ)
    (S : Finset (Fin b)) (h : eqW p ⊆ I) (hc : ct I) :
    Build I (2*(good d sel L S).card) (decS p sel L S) := by
  induction S using Finset.induction_on with
  | empty =>
    apply Build.wires
    rintro f ⟨w,_,rfl⟩
    rw [show testS p ∅ w = fun _ => True by funext; simp [testS]]
    exact hc.1
  | @insert i S hi ih =>
    let J := I ∪ decS p sel L S
    let T := insert i S
    have make : ∀ w ∈ good d sel L T, Build J 1 {testS p T w} := by
      intro w hw
      obtain ⟨h1,h0,ht⟩ := memGood.mp hw
      let v := Function.update w i 0
      have same : ∀ j ∈ S, v j = w j := by
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [v,ne]
      have hv : v ∈ good d sel L S := by
        refine memGood.mpr ⟨fun j hj => by rw [same _ hj]; exact h1 j (mem_insert_of_mem hj),?_,?_⟩
        · intro j hj
          by_cases ne : j = i
          · simp [v,ne]
          simpa [v,ne] using h0 j (by simp [T,ne,hj])
        · change (∑ j ∈ insert i S, _) ≤ L at ht
          rw [sum_insert hi] at ht
          exact le_trans (le_of_eq (sum_congr rfl (fun j hj => by rw [same j hj])))
            (le_trans (Nat.le_add_left _ _) ht)
      have old : testS p S v ∈ J := Or.inr ⟨v,hv,rfl⟩
      have bitI : (fun x => weights (p x) i = w i) ∈ J :=
        Or.inl (h ⟨i,w i,h1 i (mem_insert_self ..),rfl⟩)
      refine oneGate (fun a b _ => a ∧ b) old bitI old ?_
      intro x
      constructor
      · intro hx
        exact ⟨fun j hj => (hx j (mem_insert_of_mem hj)).trans (same j hj).symm,hx i (mem_insert_self ..)⟩
      · rintro ⟨hx,he⟩ j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact he
        exact (hx j hj).trans (same j hj)
    have c := grow hd sel L hi
    refine (connect ih (many _ (fun w => {testS p T w}) (fun _ => 1) make)).weaken
      (Set.Subset.refl _) ?_ ?_
    · simp only [sum_const,smul_eq_mul,mul_one,T]; omega
    · rintro f ⟨w,hw,rfl⟩; exact ⟨w,hw,rfl⟩

private theorem freeBound (d : Sizes b) :
    (good d false 0 univ).card ≤ ∏ i, (d i+1) := by
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp [prodSet,Fintype.card_piFinset]

private def tokens (t : Sizes b) (S : Finset (Fin b)) : Multiset (Option (Fin b)) :=
  ∑ i ∈ S, Multiset.replicate (t i) (some i)

private theorem tokCard (t : Sizes b) (S : Finset (Fin b)) :
    (tokens t S).card = ∑ i ∈ S, t i := by
  induction S using Finset.induction_on with
  | empty => simp [tokens]
  | @insert i S hi ih =>
    unfold tokens at *
    rw [sum_insert hi,sum_insert hi,Multiset.card_add,Multiset.card_replicate,ih]

private theorem tokCount (t : Sizes b) (S : Finset (Fin b)) (j : Fin b) :
    (tokens t S).count (some j) = if j ∈ S then t j else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [tokens]
  | @insert i S hi ih =>
    unfold tokens at *
    rw [sum_insert hi,Multiset.count_add,ih,Multiset.count_replicate]
    by_cases h : i = j
    · subst i; simp [hi]
    simp [h,Ne.symm h]

private def minW (d w : Sizes b) : Sizes b := fun j => minor (d j) (w j)
private def code (d w : Sizes b) (L : ℕ) : Multiset (Option (Fin b)) :=
  tokens (minW d w) univ + Multiset.replicate (L-∑ i, minW d w i) none
private def side (d w : Sizes b) (j : Fin b) := decide (w j ≤ d j - w j)

private theorem largeBound (d : Sizes b) (L : ℕ) :
    (good d true L univ).card ≤ 2^b * (L+b).choose b := by
  let T := good d true L univ
  let enc : ↥T → (Fin b → Bool) × Sym (Option (Fin b)) L := fun w =>
    (side d w.val,⟨code d w.val L,by
      have h := (memGood.mp w.property).2.2
      change (∑ i, minW d w.val i) ≤ L at h
      unfold code
      change Multiset.card _ = _
      rw [Multiset.card_add,tokCard,Multiset.card_replicate]; omega⟩)
  have inj : Function.Injective enc := by
    rintro ⟨v,hv⟩ ⟨w,hw⟩ he
    apply Subtype.ext
    funext j
    have sv : side d v j = side d w j := congrFun (congrArg Prod.fst he) j
    have sc : code d v L = code d w L := congrArg (fun r => r.2.val) he
    have hm := congrArg (Multiset.count (some j)) sc
    simp [code,tokCount,minW,minor,Multiset.count_replicate] at hm
    have av := (memGood.mp hv).1 j (mem_univ _)
    have aw := (memGood.mp hw).1 j (mem_univ _)
    simp only [side,decide_eq_decide] at sv
    change v j = w j
    omega
  have hc := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_pi_const,Sym.card_sym_eq_choose,
    Fintype.card_option,Fintype.card_fin,Fintype.card_bool] at hc
  rw [show b+1+L-1 = L+b by omega, Nat.choose_symm_of_eq_add (show L+b=L+b by rfl)] at hc
  exact hc

private theorem contract (p : X → Word d) (hd : ∀ i, 0 < d i) (sel : Bool)
    (L : ℕ) (B : ℕ) (cnt : (good d sel L univ).card ≤ B)
    (h : wires p ⊆ I) (hc : ct I) :
    Build I (6*(∑ i, d i)+2*B) (decS p sel L univ) := by
  have w := allWeights p h hc
  exact (connect w (joint p hd sel L univ Set.subset_union_right (moreCt hc _))).weaken
    (Set.Subset.refl _) (by omega) (Set.Subset.refl _)

private theorem choosePower {t n : ℕ} (ht : t ≤ n) : n^t ≤ n.choose t * t^t := by
  induction t generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ z =>
      have h : k ≤ z := by omega
      have hc := ih h
      have hp := Nat.pow_le_pow_left (show (z+1)*k ≤ z*(k+1) by nlinarith) k
      rw [mul_pow,mul_pow] at hp
      by_cases hk : k = 0
      · subst k; simp
      have hp' : 0 < k^k := pow_pos (by omega) _
      have step : (z+1)^k ≤ z.choose k * (k+1)^k := by
        apply Nat.le_of_mul_le_mul_right _ hp'
        calc
          _ ≤ z^k * (k+1)^k := hp
          _ ≤ z.choose k * k^k * (k+1)^k := Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      calc
        (z+1)^(k+1) = (z+1)*(z+1)^k := by ring
        _ ≤ (z+1)*(z.choose k*(k+1)^k) := Nat.mul_le_mul_left _ step
        _ = (z+1).choose (k+1) * (k+1)^(k+1) := by
          rw [← mul_assoc, Nat.add_one_mul_choose_eq,pow_succ (k+1) k]; ring

private theorem minChoose {N w : ℕ} (hw : w ≤ N) :
    N.choose (minor N w) = N.choose w ∧ 2*minor N w ≤ N := by
  unfold minor
  constructor
  · by_cases h : w ≤ N-w
    · rw [min_eq_left h]
    rw [min_eq_right (by omega), Nat.choose_symm hw]
  omega

private theorem oneFactor {D M N w : ℕ} (hw : w ≤ N) (hn : M ≤ N)
    (h : N.choose w ≤ 2^D) : M^(minor N w) ≤ N.choose w * D^(minor N w) := by
  obtain ⟨he,h2⟩ := minChoose hw
  let t := minor N w
  have h0 : t ≤ N := by unfold t; omega
  have est : N^t ≤ N.choose w * t^t := by simpa only [t,he] using choosePower h0
  have td : t ≤ D := by
    by_cases ht : t = 0
    · omega
    have ht0 : 0 < t^t := pow_pos (by omega) _
    have hh : 2^t ≤ N.choose w := by
      apply Nat.le_of_mul_le_mul_right _ ht0
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left h2 t).trans est
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans h)
  exact (Nat.pow_le_pow_left hn t).trans (est.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left td _)))

private theorem capBound {M D L : ℕ} (hd : ∀ i, M ≤ d i) (hD : 0 < D) (hm : D < M)
    (hl : 2^D * D^(L+1) < M^(L+1)) (x : Word d)
    (p : (∏ i, (d i).choose (weights x i)) ≤ 2^D) :
    (∑ i, minor (d i) (weights x i)) ≤ L := by
  let g := fun i => (d i).choose (weights x i)
  let t := minW d (weights x)
  have h1 : ∀ i, 1 ≤ g i := fun i => Nat.choose_pos ((x i).card_le_univ.trans (by simp))
  have each : ∀ i, M^(t i) ≤ g i * D^(t i) := by
    intro i
    apply oneFactor (by simpa [weights] using (x i).card_le_univ) (hd i)
    have le := Finset.prod_le_prod_of_subset_of_one_le' (f:=g)
      (Finset.subset_univ ({i} : Finset (Fin b))) (fun j _ _ => h1 j)
    exact (by simpa using le : g i ≤ ∏ j, g j).trans p
  have e := Finset.prod_le_prod' (s:=univ) (fun i _ => each i)
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at e
  have strict : ∀ v : ℕ, L+1 ≤ v → 2^D*D^v < M^v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact hl
    | succ v hv ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ih hD).trans_le (Nat.mul_le_mul_left _ hm.le)
  by_contra! h
  exact (strict _ h).not_ge (e.trans (Nat.mul_le_mul_right _ p))

private theorem weightBound {w : Word d} (sel : Bool) (L : ℕ)
    (h : (∑ i, tally sel (d i) (weights w i)) ≤ L) : weights w ∈ good d sel L univ :=
  memGood.mpr ⟨fun i _ => by simpa [weights] using (w i).card_le_univ,by simp,h⟩

private theorem orbitBound (F : Finset (Data d u r)) (x : Data d u r) (mem : x ∈ F)
    (symm : ∀ y z : Data d u r, signature y = signature z → (y ∈ F ↔ z ∈ F)) :
    (∏ i, (d i).choose (weights x.1 i)) ≤ F.card := by
  let P : Finset (Word d) := Fintype.piFinset fun i =>
    (Finset.univ : Finset (Fin (d i))).powersetCard (weights x.1 i)
  have card : P.card = ∏ i, (d i).choose (weights x.1 i) := by
    simp [P,Fintype.card_piFinset,Finset.card_powersetCard]
  rw [← card]
  refine card_le_card_of_injOn (fun y => (y,x.2)) ?_ ?_
  · intro y hy
    apply (symm _ x ?_).mpr mem
    have e : weights y = weights x.1 := by
      funext i
      exact (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hy) i)).2
    exact congrArg (fun z => (z,weights x.2.1,weights x.2.2)) e
  · intro y _ z _ he
    exact congrArg Prod.fst he

private theorem combineOr {ι : Type} (T : Finset ι) (q : ι → Signal X) (hc : ct I)
    (hq : ∀ t ∈ T, q t ∈ I) : Build I T.card {fun x => ∃ t ∈ T, q t x} := by
  induction T using Finset.induction_on with
  | empty => exact .wires (by simpa using hc.2)
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi]
    have h := ih fun t ht => hq t (mem_insert_of_mem ht)
    refine connect h ?_
    have a : q i ∈ (I ∪ {fun x => ∃ t ∈ T, q t x}) := Or.inl (hq _ (mem_insert_self ..))
    have b' : (fun x => ∃ t ∈ T, q t x) ∈ (I ∪ {fun x => ∃ t ∈ T, q t x}) := Or.inr rfl
    exact oneGate (fun u v _ => u ∨ v) a b' a (by simp)

end
end MixedBlocks

open MixedBlocks
theorem solution {b s r D M L : ℕ} (d : MixedBlocks.Sizes b) (u : MixedBlocks.Sizes s)
    (F : Finset (MixedBlocks.Data d u r))
    (hD : 0 < D) (hm : D < M) (hl : 2^D * D^(L+1) < M^(L+1))
    (hd : ∀ i, M ≤ d i) (hu : ∀ j, 0 < u j) (hsmall : ∀ j, u j < M)
    (hf : F.card ≤ 2^D)
    (symm : ∀ x y : MixedBlocks.Data d u r,
      MixedBlocks.signature x = MixedBlocks.signature y → (x ∈ F ↔ y ∈ F)) :
    MixedBlocks.Bound d u r D M L F := by
  classical
  let I := inputs d u r
  let H := 2^b * (L+b).choose b
  let W := ∏ i, (u i+1)
  let A := good d true L univ
  let Y := good u false 0 univ
  let Z := good (one r) false 0 univ
  let T := F.image signature
  have a : A.card ≤ H := largeBound d L
  have y : Y.card ≤ W := freeBound u
  have z : Z.card ≤ 2^r := by simpa [one,Z] using freeBound (one r)
  have contained : T ⊆ A ×ˢ (Y ×ˢ Z) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    have p := capBound hd hD hm hl x.1 ((orbitBound F x hx symm).trans hf)
    exact Finset.mem_product.mpr ⟨weightBound true L p,Finset.mem_product.mpr
      ⟨weightBound false 0 (by simp [tally]),weightBound false 0 (by simp [tally])⟩⟩
  constructor
  · refine le_min (Finset.card_image_le.trans hf) ?_
    calc
      T.card ≤ (A ×ˢ (Y ×ˢ Z)).card := card_le_card contained
      _ ≤ H * (W * 2^r) := by rw [card_product,card_product]; exact Nat.mul_le_mul a (Nat.mul_le_mul y z)
      _ = 2^r * space L u d := by unfold H W space; ring
  have hc : ct I := ⟨Or.inl (Or.inl (Or.inl (Set.mem_insert ..))),Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
  let p : Data d u r → Word d := Prod.fst
  let q : Data d u r → Word u := fun x => x.2.1
  let v : Data d u r → Word (one r) := fun x => x.2.2
  have da := contract p (fun i => hD.trans_le (hm.le.trans (hd i))) true L H a
    (fun _ hg => Or.inl (Or.inl (Or.inr hg))) hc
  have dy := contract q hu false 0 W y (fun _ hg => Or.inl (Or.inr hg)) hc
  have dz := contract v (fun _ => by simp [one]) false 0 (2^r) z (fun _ hg => Or.inr hg) hc
  let J := I ∪ (decS p true L univ ∪ decS q false 0 univ)
  let pair := fun t : Sizes b × Sizes s => (fun x : Data d u r => weights (p x) = t.1 ∧ weights (q x) = t.2)
  have make : ∀ t ∈ A ×ˢ Y, Build J 1 {pair t} := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    have ha : testS p univ t.1 ∈ J := Or.inr (Or.inl ⟨t.1,h1,rfl⟩)
    have hb : testS q univ t.2 ∈ J := Or.inr (Or.inr ⟨t.2,h2,rfl⟩)
    exact oneGate (fun f g _ => f ∧ g) ha hb hb (by simp [pair,testS,funext_iff])
  have pj := many (A ×ˢ Y) (fun t => {pair t}) (fun _ => 1) make
  have prev := (par (connect (par da dy) pj) dz)
  let K := I ∪ ({g | ∃ t ∈ A ×ˢ Y, g ∈ ({pair t} : Set (Signal (Data d u r)))} ∪
    decS v false 0 univ)
  let row := fun t : Sizes b × Sizes s × Sizes r => fun x : Data d u r => signature x = t
  have rows : ∀ t ∈ T, Build K 1 {row t} := by
    rintro ⟨f,g,h⟩ ht
    obtain ⟨h1,h2⟩ := mem_product.mp (contained ht)
    obtain ⟨h2,h3⟩ := mem_product.mp h2
    have ha : pair (f,g) ∈ K := Or.inr (Or.inl ⟨(f,g),mem_product.mpr ⟨h1,h2⟩,rfl⟩)
    have hb : testS v univ h ∈ K := Or.inr (Or.inr ⟨h,h3,rfl⟩)
    exact oneGate (fun i j _ => i ∧ j) ha hb hb (by simp [row,signature,testS,funext_iff,pair,p,q,v,and_assoc])
  have pr := many T (fun t => {row t}) (fun _ => 1) rows
  let R : Set (Signal (Data d u r)) := {g | ∃ t ∈ T, g ∈ ({row t} : Set (Signal (Data d u r)))}
  have pc : ct (K ∪ R) := moreCt (show ct K from moreCt hc _) R
  have po := combineOr T row pc (fun t ht => Or.inr ⟨t,ht,rfl⟩)
  have total := connect prev (connect pr po)
  have ew : (fun x => ∃ t ∈ T, row t x) = (fun x => x ∈ F) := by
    funext x
    apply propext
    constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      exact (symm _ _ he).mpr hw
    · intro hx; exact ⟨_,mem_image_of_mem _ hx,rfl⟩
  rw [ew] at total
  have hp : 1 ≤ H := Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  have wp : 1 ≤ W := Finset.one_le_prod (by intro i _; omega)
  have pa := Nat.mul_le_mul a y
  have hh : H ≤ H*W := by simpa using Nat.mul_le_mul_left H wp
  have hw : W ≤ H*W := by simpa using Nat.mul_le_mul_right W hp
  refine total.weaken (Set.Subset.refl _) ?_ (Set.Subset.refl _)
  change _ ≤ 6*((∑ i, d i)+(∑ i, u i)+r) + 5*(H*W)+2*2^r+2*T.card
  simp only [sum_const,card_product,smul_eq_mul,mul_one,one,card_univ,Fintype.card_fin]
  omega
