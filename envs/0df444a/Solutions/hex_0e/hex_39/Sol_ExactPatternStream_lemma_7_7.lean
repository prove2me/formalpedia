-- Prove2me | solution 1 for ExactPatternStream.lemma_7_7
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:24.195366+00:00
-- url     : https://prove2.me/submissions/5e21a117-2354-476f-9fda-15294efd2dc6

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_aa.hex_a9.Def_ExactPatternStream_ParseTree
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Definitions.hex_6e.hex_4c.Def_ExactPatternStream_Counters
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Theorems.hex_85.hex_dc.Thm_ExactPatternStream_lemma_4_15


namespace ExactPatternStream.ResidualProof
open ExactPatternStream Polynomial

/-- Residual leaves belong to the raw alphabet with one extra padding symbol. -/
def Legal (σ : ℕ) : Leaf → Prop
  | .sym a => a<σ
  | .hash => True
  | .guard => False

theorem enc_inj {p σ : ℕ} [Fact p.Prime] (hp : σ<p) {a b : Leaf}
    (ha : Legal σ a) (hb : Legal σ b) (he : fpEnc p a = fpEnc p b) : a=b := by
  have h := congrArg ZMod.val he
  have hv (x : ℕ) (hx : x<σ) : (fpEnc p (.sym x)).val = x+1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hz : (fpEnc p .hash).val=0 := ZMod.val_zero
  change (fpEnc p a).val = (fpEnc p b).val at h
  cases a with
  | guard => exact False.elim ha
  | hash =>
    cases b with
    | guard => exact False.elim hb
    | hash => rfl
    | sym y => rw [hz, hv y hb] at h; omega
  | sym x =>
    cases b with
    | guard => exact False.elim hb
    | hash => rw [hv x ha, hz] at h; omega
    | sym y =>
      rw [hv x ha, hv y hb] at h
      congr 1
      omega

private theorem range_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

noncomputable def wordPoly (p : ℕ) (X : List Leaf) : Polynomial (ZMod p) :=
  ∑ i ∈ Finset.range X.length, monomial (X.length-1-i) (fpEnc p (X.getD i .hash))

theorem eval_wordPoly {p : ℕ} (a : ZMod p) (X : List Leaf) :
    (wordPoly p X).eval a = (fR a X).2 := by
  unfold wordPoly fR
  rw [range_sum]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem coeff_wordPoly {p : ℕ} (X : List Leaf) {j : ℕ} (hj : j<X.length) :
    (wordPoly p X).coeff (X.length-1-j) = fpEnc p (X.getD j .hash) := by
  classical
  unfold wordPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp only [Finset.mem_range] at hi
    have h : X.length-1-i ≠ X.length-1-j := by omega
    simp [Polynomial.coeff_monomial,h,h.symm]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

theorem degree_wordPoly {p : ℕ} (X : List Leaf) : (wordPoly p X).natDegree ≤ X.length := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem wordPoly_inj {p σ : ℕ} [Fact p.Prime] (hp : σ<p) (X Y : List Leaf)
    (hX : ∀ l∈X, Legal σ l) (hY : ∀ l∈Y, Legal σ l) (hl : X.length=Y.length)
    (hpoly : wordPoly p X=wordPoly p Y) : X=Y := by
  apply List.ext_getElem hl
  intro j hx hy
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff (X.length-1-j)) hpoly
  change (wordPoly p X).coeff _ = (wordPoly p Y).coeff _ at hc
  rw [coeff_wordPoly X hx,hl,coeff_wordPoly Y hy] at hc
  apply enc_inj hp (hX _ (List.getElem_mem hx)) (hY _ (List.getElem_mem hy))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using hc

/-- At most |R| values of the independently sampled field element let any fixed, unequal
residual candidate pass. Unequal lengths fail for every value. -/
theorem collision_count {p σ : ℕ} [Fact p.Prime] (hp : σ<p) (X R : List Leaf)
    (hX : ∀ l∈X, Legal σ l) (hR : ∀ l∈R, Legal σ l) (hne : X≠R) :
    (Finset.univ.filter (fun a : ZMod p => fR a X = fR a R)).card ≤ R.length := by
  classical
  by_cases hl : X.length=R.length
  · let D := wordPoly p X - wordPoly p R
    have hd : D≠0 := sub_ne_zero.mpr (fun he => hne (wordPoly_inj hp X R hX hR hl he))
    have hs : (Finset.univ.filter (fun a : ZMod p => fR a X = fR a R)) ⊆ D.roots.toFinset := by
      intro a ha
      have he := congrArg Prod.snd (Finset.mem_filter.mp ha).2
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hd).2
      simpa [D,Polynomial.IsRoot,Polynomial.eval_sub,eval_wordPoly,sub_eq_zero] using he
    calc
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hs
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' _
      _ ≤ max (wordPoly p X).natDegree (wordPoly p R).natDegree := Polynomial.natDegree_sub_le ..
      _ ≤ R.length := max_le ((degree_wordPoly X).trans_eq hl) (degree_wordPoly R)
  · have he : Finset.univ.filter (fun a : ZMod p => fR a X = fR a R) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hl (congrArg Prod.fst (Finset.mem_filter.mp ha).2)
    simp [he]

end ExactPatternStream.ResidualProof

namespace ExactPatternStream.ResidualProof
open ExactPatternStream

/- The group-product and padding estimates below are from the checked proof of Lemma 4.16.
The public statement of that lemma quantifies its constant existentially. Here the residual
probability estimate uses the explicit polynomial bound from that proof. -/
/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := padCount_le c (x - prev)
    omega

private theorem padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

/- Read off the run starting at the second label. Its maximality guarantees
   that the next label differs, so it is a valid trigger. -/
private theorem run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

/- The number of parents times the group size is at most the padded length,
   even when the annotation array is shorter than the list of expanded nodes. -/
private theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

/- If g ≥ 3 and g q  ≤  2 p, then g q³  ≤  p³ since 8  ≤  g².
   This makes the cubic potential telescope without an estimate for h. -/
private theorem cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private def groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

private theorem groupProduct_single (l : Level) : groupProduct [l] = 1 := by
  simp [groupProduct, topIndex]

private theorem groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    groupProduct (l :: B) = (l.c + 2) * groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv


theorem height_pow (F : GroupHash) (P T : List ℕ) :
    2 ^ topIndex (build F P T)  ≤  (P.length+1)^3 := by
  let B := build F P T
  have lo : 2^topIndex B  ≤  groupProduct B := by
    calc
      _ = ∏ _i ∈ Finset.range (topIndex B), (2:ℕ) := by simp
      _  ≤  _ := Finset.prod_le_prod' (fun i _ => show 2 ≤ (lvl B i).c+2 by omega)
  have hb := groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  exact lo.trans (by simpa [B,build,Nat.max_eq_right] using hb)

private theorem text_nodes_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ j, let B := buildFrom F fuel i w P AP T AT RP RT sP sT
      j<B.length → (lvl B j).T.length ≤ T.length := by
  intro j
  dsimp only
  induction fuel generalizing j i w P AP T AT RP RT sP sT with
  | zero =>
    intro hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    exact le_rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · cases j with
      | zero => intro; exact le_rfl
      | succ j =>
        intro h
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at h
        have hh := ih _ _ _ _ _ _ _ _ _ _ j h
        apply hh.trans
        obtain ⟨_,_,huv⟩ := trigger_parameters (labels P) h₁ h₂
        have hh' := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ T AT huv
        nlinarith

theorem text_nodes (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).T.length  ≤  T.length := by
  let B := build F P T
  have hB : B ≠ [] := by dsimp [B,build]; apply buildFrom_ne_nil
  have h : topIndex B<B.length := by
    have := List.length_pos_iff.mpr hB
    dsimp [topIndex]; omega
  simpa [B,build] using text_nodes_aux F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] [] (topIndex B) h

end ExactPatternStream.ResidualProof

namespace ExactPatternStream.ResidualProof
open ExactPatternStream

def GoodTree (σ : ℕ) (t : ParseTree) : Prop := ∀ l∈t.leaves, Legal σ l

private theorem padding_good (σ i w : ℕ) : GoodTree σ (.padding i w) := by
  intro l hl
  have h : l = .hash := (List.mem_replicate.mp hl).2
  simp [h,Legal]

private theorem parent_good {σ : ℕ} (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ)
    (g : List (Bool × ParseTree)) (h : ∀ x∈g, GoodTree σ x.2) :
    GoodTree σ (parentNode F i u v c g) := by
  intro l hl
  change l∈ParseTree.leavesChildren g at hl
  induction g with
  | nil => simp [ParseTree.leavesChildren] at hl
  | cons x xs ih =>
    rcases x with ⟨b,t⟩
    rw [ParseTree.leavesChildren,List.mem_append] at hl
    rcases hl with h1|h2
    · exact h _ (.head _) _ h1
    · exact ih (fun a ha => h a (.tail _ ha)) h2

private theorem rho_zero (S : List Label) (A : List Bool) (u : Label) (c : ℕ) (v : Label) :
    padRho S A u c v 0 = 0 := by
  unfold padRho
  cases trigOcc S A u c v <;> simp [padShift]

private theorem expand_good {σ start : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ)
    (i w : ℕ) (hρ : ρ 0 = 0) (hstart : start ≤ 1)
    (hs : ∀ j (hj : j<S.length), start ≤ j → GoodTree σ S[j])
    (x : ℕ) (hx : x<(expand S ρ (.padding i w)).length) (hxs : start ≤ x) :
    GoodTree σ (expand S ρ (.padding i w))[x] := by
  simp only [expand,List.getElem_map,List.getElem_range]
  split
  · rename_i j h
    have hm := List.mem_of_find?_eq_some h
    have hval := List.find?_some h
    simp only [List.mem_range] at hm
    simp only [beq_iff_eq] at hval
    have hj : start ≤ j := by
      by_contra! hlt
      have hz : j=0 := by omega
      rw [hz,hρ] at hval
      omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm] using hs j hm hj
  · exact padding_good _ _ _

private theorem padLoop_length_lower {α : Type} (S : List α) (u : α) (c : ℕ) (v mark : α)
    (prev : ℕ) (xs : List ℕ) (h : ∀ x∈xs, x+c+1 ≤ S.length) :
    S.length-prev  ≤  (padLoop S u c v mark prev xs).2.length := by
  induction xs generalizing prev with
  | nil => simp [padLoop,slice]
  | cons x xs ih =>
    have hx := h x (.head _)
    have ht := ih (x+c+1) (fun y hy => h y (.tail _ hy))
    simp only [padLoop, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      slice, List.length_take, List.length_drop]
    omega

private theorem padGroup_nonempty (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (h : c+2 ≤ S.length) :
    0 < (padGroup F i w u c v S A).2.2.2.2.1.length := by
  let ls := labels S
  let A' := (pad ls A u c v (.marker i)).2
  let ht := expand S (padRho ls A u c v) (.padding i w)
  have htr : ∀ x∈trigOcc ls A u c v, x+c+1 ≤ ls.length := by
    intro x hx
    have hxr := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at hxr
    omega
  have ha : S.length ≤ A'.length := by
    have hh := padLoop_length_lower ls u c v (.marker i) 0 _ htr
    simp only [ls, labels, List.length_map, Nat.sub_zero] at hh
    change _  ≤  (_ :: _).length
    exact hh.trans (Nat.le_succ _)
  have ht' : S.length ≤ ht.length := by simp [ht,expand,padRho]
  have hz : c+2  ≤  (A'.zip ht).length := by simp; omega
  change 0<((List.range ((A'.zip ht).length / (c+2))).map _).length
  simpa using Nat.div_pos hz (by omega)

/-- A main level with possible guard only at index zero behaves the same way after grouping.
Every residual node consists of legal leaf symbols. The text side uses start = 0 throughout. -/
private theorem grouped_good {σ start : ℕ} (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (hb : start ≤ 1)
    (hs : ∀ j (hj : j<S.length), start ≤ j → GoodTree σ S[j])
    (hspan : start=0 ∨ c+2 ≤ S.length) :
    let g := padGroup F i w u c v S A
    (∀ j (hj : j<g.2.2.2.2.1.length), start ≤ j → GoodTree σ g.2.2.2.2.1[j]) ∧
      ∀ t∈g.2.2.2.2.2.2, GoodTree σ t := by
  let ls := labels S
  let ρ := padRho ls A u c v
  let A' := (pad ls A u c v (.marker i)).2
  let H := expand S ρ (.padding i w)
  let Z := A'.zip H
  let g := c+2
  let q := Z.length/g
  have hZ (j : ℕ) (hj : j<Z.length) (hk : start ≤ j) : GoodTree σ Z[j].2 := by
    have hh : j<H.length := hj.trans_le (by simp [Z])
    have he := expand_good S ρ i w (rho_zero ls A u c v) hb hs j hh hk
    simpa [Z] using he
  have part (a b : ℕ) (ha : start ≤ a) :
      ∀ z∈slice Z a b, GoodTree σ z.2 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    have hlen : a+j<Z.length := by
      simp only [slice,List.length_take,List.length_drop] at hj
      omega
    simpa [slice,List.getElem_take,List.getElem_drop] using hZ (a+j) hlen (by omega)
  constructor
  · intro j hj hj'
    have hjmap : j<((List.range q).map (fun y => parentNode F i u v c (slice Z (y*g) ((y+1)*g)))).length := hj
    change GoodTree σ (((List.range q).map (fun y => parentNode F i u v c (slice Z (y*g) ((y+1)*g))))[j]'hjmap)
    simp only [List.getElem_map,List.getElem_range]
    apply parent_good
    apply part
    dsimp [g]; nlinarith
  · intro t ht
    change t∈(slice Z (q*g) Z.length).map Prod.snd at ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    apply part _ _ _ z hz
    rcases hspan with hz|hsiz
    · omega
    · have hq := padGroup_nonempty F i w u c v S A hsiz
      change 0<((List.range q).map _).length at hq
      simp only [List.length_map,List.length_range] at hq
      dsimp [g]; nlinarith

private def LegalLevel (σ : ℕ) (L : Level) : Prop :=
  (∀ l∈L.Res, Legal σ l) ∧ ∀ l∈L.Tbar, Legal σ l

private theorem current_good {σ : ℕ} (L : Level)
    (hp : ∀ z∈L.stackP, GoodTree σ z) (ht : ∀ z∈L.T, GoodTree σ z)
    (hs : ∀ z∈L.stackT, GoodTree σ z) : LegalLevel σ L := by
  constructor
  · intro l hl
    obtain ⟨t,ht',hl'⟩ := List.mem_flatMap.mp hl
    exact hp t ht' l hl'
  · intro l hl
    obtain ⟨t,ht',hl'⟩ := List.mem_flatMap.mp hl
    rcases List.mem_append.mp ht' with ht'|ht'
    · exact ht _ ht' l hl'
    · exact hs _ ht' l hl'

private theorem levels_good {σ : ℕ} (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ j (hj : j<P.length), 1 ≤ j → GoodTree σ P[j])
    (ht : ∀ z∈T, GoodTree σ z) (hrp : ∀ z∈sP, GoodTree σ z) (hrt : ∀ z∈sT, GoodTree σ z) :
    ∀ L∈buildFrom F fuel i w P AP T AT RP RT sP sT, LegalLevel σ L := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    intro L hL
    simp only [buildFrom,List.mem_singleton] at hL
    subst L
    exact current_good _ hrp ht hrt
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro L hL; rw [List.mem_singleton] at hL; subst L; exact current_good _ hrp ht hrt
    · intro L hL; rw [List.mem_singleton] at hL; subst L; exact current_good _ hrp ht hrt
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hL
      · exact current_good _ hrp ht hrt
      · obtain ⟨_,hg,_⟩ := trigger_parameters (labels P) h1 h2
        simp only [labels,List.length_map] at hg
        obtain ⟨hp',hrp'⟩ := grouped_good F i w ((labels P).getD 1 default) (runLength (labels P) ((labels P).getD 1 default)) ((labels P).getD (runLength (labels P) ((labels P).getD 1 default)+1) default) P AP (by decide : 1 ≤ 1) hp (.inr hg)
        obtain ⟨ht',hrt'⟩ := grouped_good F i w ((labels P).getD 1 default) (runLength (labels P) ((labels P).getD 1 default)) ((labels P).getD (runLength (labels P) ((labels P).getD 1 default)+1) default) T AT (by decide : 0 ≤ 1)
          (fun j hj _ => ht _ (List.getElem_mem hj)) (Or.inl rfl)
        apply ih _ _ _ _ _ _ _ _ _ _ hp' _ _ _ _ hL
        · intro z hz
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
          exact ht' j hj (Nat.zero_le _)
        · intro z hz; exact (List.mem_append.mp hz).elim (hrp' _) (hrp _)
        · intro z hz; exact (List.mem_append.mp hz).elim (hrt' _) (hrt _)

theorem top_leaves_legal {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) :
    let B := seededBuild P T ω
    let L := lvl B (topIndex B)
    (∀ l∈L.Res, Legal σ l) ∧ ∀ k, ∀ l∈L.scan k, Legal σ l := by
  let F := seededF ω
  let B := seededBuild P T ω
  let L := lvl B (topIndex B)
  have hn : B≠[] := by dsimp [B,seededBuild,build]; apply buildFrom_ne_nil
  have hb : topIndex B<B.length := by have h := List.length_pos_iff.mpr hn; dsimp [topIndex]; omega
  have he : L∈B := by simpa [L,lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb] using
                         List.getElem_mem (l:=B) hb
  have h := levels_good F ((rawStr P).length+2) 0 1
    (.base Leaf.guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate ((rawStr P).length+1) true)
    ((rawStr T).map (fun a => ParseTree.base (.sym a) true))
    (List.replicate ((rawStr T).length+1) true) [] [] [] [] (σ:=σ)
    (by
      intro j hj hpos
      cases j with
      | zero => omega
      | succ j =>
        intro l hl
        simp only [List.getElem_cons_succ,List.getElem_map,rawStr,ParseTree.leaves,List.mem_singleton] at hl
        subst l
        apply Fin.isLt)
    (by
      intro z hz l hl
      rcases List.mem_map.mp hz with ⟨a,ha,rfl⟩
      rcases List.mem_map.mp ha with ⟨u,_,rfl⟩
      simp only [ParseTree.leaves,List.mem_singleton] at hl
      subst l
      exact u.isLt)
    (by simp) (by simp) L he
  refine ⟨h.1,?_⟩
  intro k l hl
  exact h.2 l (List.mem_of_mem_drop (List.mem_of_mem_take hl))

end ExactPatternStream.ResidualProof

namespace ExactPatternStream.ResidualProof
open ExactPatternStream Classical

/-- Conditional on the recursive seed, bound the total number of false passes over field choices. -/
theorem candidates_count {p σ : ℕ} [Fact p.Prime] (hp : σ<p) (L : Level)
    (hR : ∀ l∈L.Res, Legal σ l) (hX : ∀ k, ∀ l∈L.scan k, Legal σ l) :
    (Finset.univ.filter (fun a : ZMod p =>
      ¬∀ k ≤ L.T.length, L.AT.getD k false = true →
        slice (labels L.T) k (k+L.c) = slice (labels L.P) 1 (L.c+1) →
        fR a (L.scan k) = fR a L.Res → L.scan k = L.Res)).card ≤
      (L.T.length+1)*L.Res.length := by
  classical
  let bad (k : ℕ) := if L.scan k=L.Res then (∅ : Finset (ZMod p)) else
    Finset.univ.filter (fun a => fR a (L.scan k)=fR a L.Res)
  have hcount (k : ℕ) : (bad k).card ≤ L.Res.length := by
    by_cases he : L.scan k=L.Res
    · simp [bad,he]
    · simpa only [bad,if_neg he] using collision_count hp (L.scan k) L.Res (hX k) hR he
  apply (Finset.card_le_card (t:=(Finset.range (L.T.length+1)).biUnion bad) ?_).trans
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (L.T.length+1), L.Res.length :=
        Finset.sum_le_sum (fun k _ => hcount k)
      _ = _ := by simp
  · intro a ha
    have h := (Finset.mem_filter.mp ha).2
    push Not at h
    obtain ⟨k,hk,_,_,he,hne⟩ := h
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),by simp [bad,hne,he]⟩

private theorem uniform_complement{S : Type*} [Fintype S] [Nonempty S] (E : S → Prop) :
    unifProb E + unifProb (fun s => ¬E s) = 1 := by
  classical
  unfold unifProb
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, div_self]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S).ne'

private theorem product_bad {S U : Type} [Fintype S] [Fintype U] [Nonempty S] [Nonempty U]
    (E : S×U → Prop) (b : ℕ) (h : ∀ s:S, (Finset.univ.filter (fun u : U => ¬E (s,u))).card ≤ b) :
    1 - (b:ℝ)/(Fintype.card U : ℝ) ≤ unifProb E := by
  classical
  have ht : (Finset.univ.filter (fun s:S×U => ¬E s)).card =
      ∑ s:S, (Finset.univ.filter (fun u:U => ¬E (s,u))).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hsum : (Finset.univ.filter (fun s:S×U => ¬E s)).card ≤ Fintype.card S*b := by
    rw [ht]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun s _ => h s)
  have hprob : unifProb (fun s => ¬E s) ≤ (b:ℝ)/(Fintype.card U:ℝ) := by
    unfold unifProb
    rw [Fintype.card_prod, Nat.cast_mul]
    have hcS : (0:ℝ)<Fintype.card S := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card S)
    have hcU : (0:ℝ)<Fintype.card U := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card U)
    apply (div_le_div_iff₀ (mul_pos hcS hcU) hcU).2
    have hc': (((Finset.univ.filter (fun s:S×U => ¬E s)).card):ℝ) ≤ Fintype.card S*b := by exact_mod_cast hsum
    have hh := mul_le_mul_of_nonneg_right hc' hcU.le
    rw [mul_assoc, mul_left_comm (Fintype.card S:ℝ) (b:ℝ)] at hh
    convert hh using 1
    congr 3
    ext x
    simp
  linarith [uniform_complement E]

/-- A convenient degree budget. The explicit cubic size estimate from the proof of
Lemma 4.16 leaves ample slack in the fixed field-size exponent. -/
theorem residual_budget {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length) (hn : T.length ≤ 2*P.length) :
    let B := seededBuild P T ω
    let L := lvl B (topIndex B)
    (L.T.length+1)*L.Res.length ≤ 2^(3*bigL σ P.length) := by
  let F := seededF ω
  let B := seededBuild P T ω
  let h := topIndex B
  let L := lvl B h
  obtain ⟨_,hsizes⟩ := ExactPatternStream.lemma_4_15
  obtain ⟨_,hsizes⟩ := hsizes F (rawStr P) (rawStr T) (by simpa [rawStr] using hm)
    (by simpa [rawStr] using hmn) (by simpa [rawStr] using hn)
  have hp : L.Pbar.length ≤ 2^(h+1)*P.length := by
    simpa [h,L,B,seededBuild,F,rawStr] using (hsizes h le_rfl).1
  have hr : L.Res.length ≤ L.Pbar.length := by simp [Level.Res,Level.Pbar,leavesOf]
  have ht : L.T.length ≤ T.length := by
    simpa [L,h,B,seededBuild,F,rawStr] using (text_nodes F (rawStr P) (rawStr T))
  have hh : 2^h ≤ (P.length+1)^3 := by
    simpa [h,B,seededBuild,F,rawStr] using (height_pow F (rawStr P) (rawStr T))
  let q := Nat.clog 2 (P.length+σ)
  let U := 2^q
  have hσ : 0<σ := by
    have hx : 0<P.length := hm
    exact lt_of_le_of_lt (Nat.zero_le _) (P[0]'hx).isLt
  have hpu : P.length+1 ≤ U := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  have hu : 2≤U := by omega
  have htm : L.T.length+1 ≤ 2*U := by omega
  have hrm : L.Res.length ≤ 2*U^4 := by
    calc
      _ ≤ 2^(h+1)*P.length := hr.trans hp
      _ ≤ 2*(P.length+1)^3*P.length := by rw [Nat.pow_succ]; nlinarith [Nat.mul_le_mul_right P.length hh]
      _ ≤ 2*U^3*U := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpu 3)) (by omega)
      _ = _ := by ring
  change (L.T.length+1)*L.Res.length ≤ _
  calc
    _ ≤ (2*U)*(2*U^4) := Nat.mul_le_mul htm hrm
    _ ≤ U^2*U^5 := by
      have ht : 4 ≤ U^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (U^5) ht]
    _ = 2^(q*7) := by rw [← pow_add, Nat.pow_mul]
    _ ≤ 2^(3*bigL σ P.length) := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

open Classical in
theorem residual_sound {σ : ℕ} (pR : ℕ) [Fact pR.Prime] (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (hn : T.length ≤ 2*P.length)
    (hp : 2^(4*bigL σ P.length)<pR) :
    1-(2:ℝ)⁻¹^bigL σ P.length ≤
      unifProb (fun s : Seeds σ P.length × ZMod pR =>
        let B:=seededBuild P T s.1
        let L:=lvl B (topIndex B)
        ∀ k ≤ L.T.length, L.AT.getD k false=true →
        slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
        fR s.2 (L.scan k)=fR s.2 L.Res → L.scan k=L.Res) := by
  let b := bigL σ P.length
  have hσ : σ<pR := by
    calc
      σ ≤ P.length+σ := by omega
      _ ≤ 2^Nat.clog 2 (P.length+σ) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(4*b) := Nat.pow_le_pow_right (by decide) (by dsimp [b,bigL]; omega)
      _ < _ := hp
  let E (s : Seeds σ P.length × ZMod pR) : Prop :=
    let B:=seededBuild P T s.1
    let L:=lvl B (topIndex B)
    ∀ k ≤ L.T.length, L.AT.getD k false=true →
      slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
      fR s.2 (L.scan k)=fR s.2 L.Res → L.scan k=L.Res
  have hu := product_bad E (2^(3*b)) (fun s => (candidates_count hσ _
    (top_leaves_legal P T s).1 (top_leaves_legal P T s).2).trans (residual_budget P T s hm hmn hn))
  change 1-(2:ℝ)⁻¹^b ≤ unifProb E
  apply le_trans _ hu
  rw [ZMod.card]
  have hb : (0:ℝ)<(2:ℝ)^b := by positivity
  have hp' : (2:ℝ)^(4*b) ≤ (pR:ℝ) := by exact_mod_cast hp.le
  have hpr : (0:ℝ)<pR := by exact_mod_cast (Fact.out : pR.Prime).pos
  apply sub_le_sub_left
  rw [inv_pow, ← one_div, div_le_div_iff₀ hpr hb]
  push_cast
  simpa only [← pow_add, show 3*b+b=4*b by omega, one_mul] using hp'

end ExactPatternStream.ResidualProof

open ExactPatternStream

theorem solution {σ : ℕ} (pR : ℕ) [Fact pR.Prime] (P T : List (Fin σ)) (hm : 1 ≤ P.length)
    (hmn : P.length ≤ T.length) (hn : T.length ≤ 2 * P.length)
    (hp : 2 ^ (4 * bigL σ P.length) < pR) :
    1 - (2 : ℝ)⁻¹ ^ bigL σ P.length ≤
      unifProb (fun s : Seeds σ P.length × ZMod pR =>
        let B := seededBuild P T s.1
        let L := lvl B (topIndex B)
        ∀ k ≤ L.T.length, L.AT.getD k false = true →
          slice (labels L.T) k (k + L.c) = slice (labels L.P) 1 (L.c + 1) →
          fR s.2 (L.scan k) = fR s.2 L.Res → L.scan k = L.Res) := by
  exact ResidualProof.residual_sound pR P T hm hmn hn hp
