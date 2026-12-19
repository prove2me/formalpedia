-- Prove2me | solution 1 for P06_WeightedSourceLinearization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:09:38.085233+00:00
-- url     : https://prove2.me/submissions/b599987f-7a58-4562-b8e6-6440b896aec6

import Definitions.hex_4e.hex_75.Def_P06_WeightedSourceLinearizationModel
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
namespace WeightedIPS
open MvPolynomial
variable {n m : Nat} {F : Bank n m} {p q : R n m} {k h i j w D : Nat}

theorem scale_bound (hw : ∀ a, (F a).totalDegree ≤ w) (k : Nat)
    (hp : p.totalDegree ≤ D) : (scale F k p).natDegree ≤ max 1 w * D := by
  have hw' (v) : wt F v ≤ max 1 w := by
    cases v with
    | inl i => exact le_max_left _ _
    | inr a => exact (hw a).trans (le_max_right _ _)
  rw [as_sum p, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [scale, aeval_monomial, Polynomial.algebraMap_apply]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have h := (le_totalDegree hd).trans hp
  apply le_trans _ (Nat.mul_le_mul_left (max 1 w) h)
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_comm (max 1 w)]
  exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_monomial_le _).trans (hw' v)))

theorem reconstruct (hw : ∀ a, (F a).totalDegree ≤ w) (k : Nat)
    (hp : p.totalDegree ≤ D) :
    (∑ h ∈ Finset.range (max 1 w * D + 1), layer F p k h) = sub (active F k) p := by
  have he : (Polynomial.evalRingHom (1 : R n m)).comp (scale F k).toRingHom =
      (sub (active F k)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [scale, sub, Polynomial.algebraMap_apply]
    · intro v
      simp [scale, sub, Polynomial.eval_monomial, value]
  have h := DFunLike.congr_fun he p
  change Polynomial.eval 1 (scale F k p) = sub (active F k) p at h
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (scale_bound hw k hp))] at h
  simpa only [one_pow, mul_one, layer] using h

theorem Linear.vanish (hl : Linear p) : sub 0 p = 0 := by
  induction hl with
  | zero => simp
  | source j => simp [sub]
  | plus _ _ h g => rw [map_add,h,g,zero_add]
  | times _ _ h => rw [map_mul,h,mul_zero]

theorem rawZero : Raw (0 : R n m) := fun _ => map_zero _
theorem rawOne : Raw (1 : R n m) := fun _ => map_one _
theorem Raw.add (a : Raw p) (b : Raw q) : Raw (p+q) := fun z => by rw [map_add,a z,b z]
theorem Raw.mul (a : Raw p) (b : Raw q) : Raw (p*q) := fun z => by rw [map_mul,a z,b z]

structure Good (F : Bank n m) (k h : Nat) (a o r : R n m) : Prop where
  ra : Raw a
  ro : Raw o
  da : a.totalDegree ≤ h
  do' : o.totalDegree ≤ h
  lin : Linear r
  eq : sub F r = a + o
  dr : r = 0 ∨ r.totalDegree + k ≤ h

variable {a o r c d u : R n m}

theorem same (F : Bank n m) (k : Nat) (hr : Raw a) (hd : a.totalDegree ≤ h) :
    Good F k h a a 0 :=
  ⟨hr,hr,hd,hd,.zero,by rw [map_zero, CharTwo.add_self_eq_zero],Or.inl rfl⟩

theorem addDeg (hp : p = 0 ∨ p.totalDegree + k ≤ h)
    (hq : q = 0 ∨ q.totalDegree + k ≤ h) : p+q = 0 ∨ (p+q).totalDegree + k ≤ h := by
  rcases hp with hp | hp
  · simpa [hp] using hq
  rcases hq with hq | hq
  · rw [hq,add_zero]; exact Or.inr hp
  right; have := totalDegree_add p q; omega

theorem mulDeg (hp : p.totalDegree ≤ i) (hq : q = 0 ∨ q.totalDegree + k ≤ j) :
    p*q = 0 ∨ (p*q).totalDegree + k ≤ i+j := by
  rcases hq with hq | hq
  · left; rw [hq,mul_zero]
  right; have := totalDegree_mul p q; omega

theorem Good.add (f : Good F k h a o r) (g : Good F k h c d u) :
    Good F k h (a+c) (o+d) (r+u) := by
  refine ⟨f.ra.add g.ra,f.ro.add g.ro,(totalDegree_add _ _).trans (max_le f.da g.da),
    (totalDegree_add _ _).trans (max_le f.do' g.do'),.plus f.lin g.lin,?_,addDeg f.dr g.dr⟩
  rw [map_add,f.eq,g.eq]; ring

theorem Good.mul (f : Good F k i a o r) (g : Good F k j c d u) :
    Good F k (i+j) (a*c) (o*d) (c*r + o*u) := by
  refine ⟨f.ra.mul g.ra,f.ro.mul g.ro,(totalDegree_mul _ _).trans (Nat.add_le_add f.da g.da),
    (totalDegree_mul _ _).trans (Nat.add_le_add f.do' g.do'),
    .plus (.times g.ra f.lin) (.times f.ro g.lin),?_,
    addDeg (by rw [Nat.add_comm i j]; exact mulDeg g.da f.dr) (mulDeg f.do' g.dr)⟩
  rw [map_add,map_mul,map_mul,g.ra F,f.ro F,f.eq,g.eq,mul_add,mul_add,
    mul_comm c o,add_assoc,← add_assoc (o*c),CharTwo.add_self_eq_zero,zero_add,mul_comm c a]

variable {s t : Set (R n m)} {b : Nat}

theorem Built.free (hs : Built b s) : (0 : R n m) ∈ s ∧ (1 : R n m) ∈ s ∧ ∀ v, X v ∈ s := by
  induction hs with
  | inputs => exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),fun v => Or.inr (Or.inr ⟨v,rfl⟩)⟩
  | add _ _ _ ih | mul _ _ _ ih =>
    exact ⟨Set.mem_insert_of_mem _ ih.1,Set.mem_insert_of_mem _ ih.2.1,
      fun i => Set.mem_insert_of_mem _ (ih.2.2 i)⟩
  | pad _ _ ih => exact ih

def Wire (F : Bank n m) (k h : Nat) (a o : R n m) (s : Set (R n m)) :=
  a ∈ s ∧ o ∈ s ∧ ∃ r ∈ s, Good F k h a o r

theorem Wire.mono (f : Wire F k h a o s) (hst : s ⊆ t) : Wire F k h a o t := by
  obtain ⟨ha,ho,r,hr,g⟩ := f
  exact ⟨hst ha,hst ho,r,hst hr,g⟩

theorem Wire.add (f : Wire F k h a o s) (g : Wire F k h c d s) (hs : Built b s) :
    ∃ t, Built (b+3) t ∧ s ⊆ t ∧ Wire F k h (a+c) (o+d) t := by
  obtain ⟨ha,ho,r,hr,fr⟩ := f
  obtain ⟨hc,hd,u,hu,gu⟩ := g
  have h1 := hs.add ha hc
  have h2 := h1.add (Set.mem_insert_of_mem _ ho) (Set.mem_insert_of_mem _ hd)
  have h3 := h2.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hr))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu))
  exact ⟨_,h3,by intro v hv; simp [hv],by simp,by simp,_,Set.mem_insert _ _,fr.add gu⟩

theorem Wire.mul (f : Wire F k i a o s) (g : Wire F k j c d s) (hs : Built b s) :
    ∃ t, Built (b+5) t ∧ s ⊆ t ∧ Wire F k (i+j) (a*c) (o*d) t := by
  obtain ⟨ha,ho,r,hr,fr⟩ := f
  obtain ⟨hc,hd,u,hu,gu⟩ := g
  have h1 := hs.mul ha hc
  have h2 := h1.mul (Set.mem_insert_of_mem _ ho) (Set.mem_insert_of_mem _ hd)
  have h3 := h2.mul (p:=c) (q:=r) (by simp [hc]) (by simp [hr])
  have h4 := h3.mul (p:=o) (q:=u) (by simp [ho]) (by simp [hu])
  have h5 := h4.add (p:=c*r) (q:=o*u) (by simp) (by simp)
  exact ⟨_,h5,by intro v hv; simp [hv],by simp,by simp,_,Set.mem_insert _ _,fr.mul gu⟩

theorem zeroWire (F : Bank n m) (k h : Nat) (hs : Built b s) : Wire F k h 0 0 s :=
  ⟨hs.free.1,hs.free.1,0,hs.free.1,same F k rawZero (by simp)⟩

def At (F : Bank n m) (k : Nat) (p : R n m) (h : Nat) (s : Set (R n m)) :=
  Wire F k h (layer F p (k+1) h) (layer F p k h) s

theorem inputAt (hr : ∀ j, Raw (F j)) (hs : Built b s) (hf : ∀ j, F j ∈ s)
    (k h : Nat) (v : Var n m) : At F k (X v) h s := by
  simp only [At, layer, scale, aeval_X, Polynomial.coeff_monomial]
  by_cases he : wt F v = h
  · rw [if_pos he,if_pos he,← he]
    cases v with
    | inl i =>
      have hx : Raw (X (.inl i) : R n m) := by intro z; simp [sub]
      exact ⟨hs.free.2.2 _,hs.free.2.2 _,0,hs.free.1,same _ _ hx (by simp [wt,value])⟩
    | inr j =>
      simp only [value,Sum.elim_inr,wt,active]
      by_cases hj : (F j).totalDegree = k+1
      · rw [if_pos (by omega),if_neg (by omega)]
        exact ⟨hf j,hs.free.1,X (.inr j),hs.free.2.2 _,
          ⟨hr j,rawZero,le_rfl,by simp,.source j,by simp [sub],Or.inr (by simp; omega)⟩⟩
      · by_cases ha : 0 < (F j).totalDegree ∧ (F j).totalDegree ≤ k
        · rw [if_pos (by omega),if_pos ha]
          exact ⟨hf j,hf j,0,hs.free.1,same _ _ (hr j) le_rfl⟩
        · rw [if_neg (by omega),if_neg ha]
          exact zeroWire _ _ _ hs
  · rw [if_neg he,if_neg he]
    exact zeroWire _ _ _ hs

theorem constAt (F : Bank n m) (k h : Nat) (hs : Built b s) :
    At F k 0 h s ∧ At F k 1 h s := by
  simp only [At,layer,map_zero,Polynomial.coeff_zero,map_one,Polynomial.coeff_one]
  refine ⟨zeroWire _ _ _ hs,?_⟩
  split
  · exact ⟨hs.free.2.1,hs.free.2.1,0,hs.free.1,same _ _ rawOne (by simp)⟩
  · exact zeroWire _ _ _ hs

theorem convolution (F : Bank n m) (p q : R n m) (k h : Nat)
    (I : Finset (Nat × Nat)) (hi : ∀ x ∈ I, x.1+x.2=h)
    (hs : Built b s) (hp : ∀ i ≤ h, At F k p i s) (hq : ∀ i ≤ h, At F k q i s) :
    ∃ t, Built (b+8*I.card) t ∧ s ⊆ t ∧
      Wire F k h (∑ x ∈ I, layer F p (k+1) x.1 * layer F q (k+1) x.2)
        (∑ x ∈ I, layer F p k x.1 * layer F q k x.2) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (show ∃ t, Built (b+8*0) t ∧ s ⊆ t ∧ Wire F k h 0 0 t from
      ⟨s,by simpa using hs,Set.Subset.rfl,zeroWire _ _ _ hs⟩)
  | @insert x I hn ih =>
    have hx := hi x (by simp)
    obtain ⟨t,ht,hst,hw⟩ := ih (fun i h => hi i (Finset.mem_insert_of_mem h))
    have h1 : Wire F k x.1 _ _ t := Wire.mono (hp x.1 (by omega)) hst
    have h2 : Wire F k x.2 _ _ t := Wire.mono (hq x.2 (by omega)) hst
    obtain ⟨u,hu,htu,hm⟩ := h1.mul h2 ht
    rw [hx] at hm
    obtain ⟨v,hv,huv,ha⟩ := hm.add (hw.mono htu) hu
    rw [Finset.card_insert_of_notMem hn,Finset.sum_insert hn,Finset.sum_insert hn]
    exact ⟨v,hv.pad (by omega),hst.trans (htu.trans huv),ha⟩

variable {W : Nat}

theorem mulAt (hs : Built b s) (hp : ∀ i ≤ h, At F k p i s) (hq : ∀ i ≤ h, At F k q i s) :
    ∃ t, Built (b+8*(h+1)) t ∧ s ⊆ t ∧ At F k (p*q) h t := by
  have hc := convolution F p q k h (Finset.antidiagonal h)
    (fun _ hx => Finset.mem_antidiagonal.mp hx) hs hp hq
  simpa only [At,layer,map_mul,Polynomial.coeff_mul,Finset.Nat.card_antidiagonal] using hc

theorem batch (F : Bank n m) (k W : Nat) (p : R n m) (hs : Built b s)
    (step : ∀ h ≤ W, ∀ {c t}, Built c t → s ⊆ t →
      ∃ u, Built (c+8*(W+1)) u ∧ t ⊆ u ∧ At F k p h u) :
    ∃ t, Built (b+8*(W+1)*(W+1)) t ∧ s ⊆ t ∧ ∀ h ≤ W, At F k p h t := by
  suffices ∀ j ≤ W+1, ∃ t, Built (b+8*(W+1)*j) t ∧ s ⊆ t ∧ ∀ h < j, At F k p h t by
    simpa only [Nat.lt_succ_iff] using this (W+1) le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨s,by simpa using hs,Set.Subset.rfl,by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨t,ht,hst,ha⟩ := ih (by omega)
    obtain ⟨u,hu,htu,hj'⟩ := step j (by omega) ht hst
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨u,hu,hst.trans htu,?_⟩
    intro h hh
    by_cases he : h = j
    · exact he.symm ▸ hj'
    exact Wire.mono (ha h (by omega)) htu

theorem compile (F : Bank n m) (hr : ∀ j, Raw (F j)) (k W : Nat)
    (hs : Built b s) (hf : ∀ j, F j ∈ s) {g : Nat} {z : Set (R n m)}
    (hz : Built g z) :
    ∃ t, Built (b+g*(8*(W+1)*(W+1))) t ∧ s ⊆ t ∧
      ∀ p ∈ z, ∀ h ≤ W, At F k p h t := by
  induction hz with
  | inputs =>
    refine ⟨s,by simpa using hs,Set.Subset.rfl,?_⟩
    intro p hp h _
    rcases hp with rfl | rfl | ⟨v,rfl⟩
    · exact (constAt F k h hs).1
    · exact (constAt F k h hs).2
    · exact inputAt hr hs hf _ _ _
  | pad _ h ih =>
    obtain ⟨t,ht,hst,ha⟩ := ih
    exact ⟨t,ht.pad (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _),hst,ha⟩
  | @add g z p q _ hp hq ih =>
    obtain ⟨t,ht,hst,ha⟩ := ih
    have step : ∀ h ≤ W, ∀ {c u}, Built c u → t ⊆ u →
        ∃ v, Built (c+8*(W+1)) v ∧ u ⊆ v ∧ At F k (p+q) h v := by
      intro h hh c u hu htu
      obtain ⟨v,hv,huv,hw⟩ := (Wire.mono (ha p hp h hh) htu).add
        (Wire.mono (ha q hq h hh) htu) hu
      exact ⟨v,hv.pad (by omega),huv,by simpa only [At,layer,map_add,Polynomial.coeff_add] using hw⟩
    obtain ⟨v,hv,htv,hw⟩ := batch F k W _ ht step
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ⟨v,hv,hst.trans htv,?_⟩
    intro a ha' h hh
    rcases Set.mem_insert_iff.mp ha' with rfl | hm
    · exact hw _ hh
    · exact Wire.mono (ha a hm h hh) htv
  | @mul g z p q _ hp hq ih =>
    obtain ⟨t,ht,hst,ha⟩ := ih
    have step : ∀ h ≤ W, ∀ {c u}, Built c u → t ⊆ u →
        ∃ v, Built (c+8*(W+1)) v ∧ u ⊆ v ∧ At F k (p*q) h v := by
      intro h hh c u hu htu
      obtain ⟨v,hv,huv,hw⟩ := mulAt (h:=h) hu
        (fun i hi => Wire.mono (ha p hp i (by omega)) htu)
        (fun i hi => Wire.mono (ha q hq i (by omega)) htu)
      exact ⟨v,hv.pad (by omega),huv,hw⟩
    obtain ⟨v,hv,htv,hw⟩ := batch F k W _ ht step
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ⟨v,hv,hst.trans htv,?_⟩
    intro a ha' h hh
    rcases Set.mem_insert_iff.mp ha' with rfl | hm
    · exact hw _ hh
    · exact Wire.mono (ha a hm h hh) htv

variable {E g : Nat} {z : Set (R n m)}

theorem pick (ha : At F k p h s) (hs : Built b s)
    (he : layer F p (k+1) h ≠ layer F p k h → h ≤ k + E) :
    ∃ r ∈ s, Linear r ∧ r.totalDegree ≤ E ∧
      sub F r = layer F p (k+1) h + layer F p k h := by
  by_cases hq : k + E < h
  · have eq : layer F p (k+1) h = layer F p k h :=
      by_contra fun hn => (Nat.not_le.mpr hq) (he hn)
    exact ⟨0,hs.free.1,.zero,by simp,by rw [eq,map_zero,CharTwo.add_self_eq_zero]⟩
  obtain ⟨_,_,r,hr,f⟩ := ha
  refine ⟨r,hr,f.lin,?_,f.eq⟩
  rcases f.dr with h | h
  · simp [h]
  · omega

theorem foldLayers (hs : Built b s) (ha : ∀ h ≤ W, At F k p h s)
    (he : ∀ h ≤ W, layer F p (k+1) h ≠ layer F p k h → h ≤ k + E)
    (j : Nat) (hj : j ≤ W+1) :
    ∃ t r, Built (b+j) t ∧ s ⊆ t ∧ r ∈ t ∧ Linear r ∧ r.totalDegree ≤ E ∧
      sub F r = (∑ i ∈ Finset.range j, layer F p (k+1) i) +
        (∑ i ∈ Finset.range j, layer F p k i) := by
  induction j with
  | zero => exact ⟨s,0,hs,Set.Subset.rfl,hs.free.1,.zero,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨t,r,ht,hst,hr,hl,hd,hh⟩ := ih (by omega)
    obtain ⟨u,hu,ul,ud,ue⟩ := pick (ha j (by omega)) hs (he j (by omega))
    refine ⟨_,r+u,ht.add hr (hst hu),hst.trans (Set.subset_insert _ _),Set.mem_insert _ _,
      .plus hl ul,(totalDegree_add _ _).trans (max_le hd ud),?_⟩
    rw [map_add,hh,ue,Finset.sum_range_succ,Finset.sum_range_succ]
    ring

theorem transport (hr : ∀ j, Raw (F j)) (hw : ∀ j, (F j).totalDegree ≤ w)
    (hp : p.totalDegree ≤ D) (hz : Built g z) (hm : p ∈ z)
    (hs : Built b s) (hf : ∀ j, F j ∈ s) (h0 : sub 0 p = 0)
    (he : ∀ k < w, ∀ h ≤ max 1 w * D, layer F p (k+1) h ≠ layer F p k h → h ≤ k + E)
    (j : Nat) (hj : j ≤ w) :
    ∃ t r, Built (b+j*overhead g (max 1 w * D)) t ∧ s ⊆ t ∧ r ∈ t ∧
      Linear r ∧ r.totalDegree ≤ E ∧ sub F r = sub (active F j) p := by
  induction j with
  | zero =>
    have hz' : active F 0 = 0 := by
      funext i
      unfold active
      rw [if_neg (by omega)]; rfl
    exact ⟨s,0,by simpa using hs,Set.Subset.rfl,hs.free.1,.zero,by simp,by rw [hz',h0,map_zero]⟩
  | succ j ih =>
    obtain ⟨t,r,ht,hst,htr,hl,hd,hh⟩ := ih (by omega)
    obtain ⟨u,hu,htu,ha⟩ := compile F hr j (max 1 w * D) ht (fun i => hst (hf i)) hz
    obtain ⟨v,q,hv,huv,hq,ql,qd,qe⟩ := foldLayers hu (ha p hm) (he j (by omega)) _ le_rfl
    have hb := hv.add hq (huv (htu htr))
    refine ⟨_,q+r,hb.pad ?_,(hst.trans (htu.trans huv)).trans (Set.subset_insert _ _),
      Set.mem_insert _ _,.plus ql hl,(totalDegree_add _ _).trans (max_le qd hd),?_⟩
    · rw [Nat.succ_mul j]
      simp [overhead, Nat.add_assoc]
    · rw [map_add,qe,hh,reconstruct hw _ hp,reconstruct hw _ hp,add_assoc,
        CharTwo.add_self_eq_zero,add_zero]

theorem active_full (hw : ∀ j, (F j).totalDegree ≤ w) (hn : ¬ ∃ j, F j = 1) :
    active F w = F := by
  funext j
  by_cases h : 0 < (F j).totalDegree
  · exact if_pos ⟨h,hw j⟩
  have he := totalDegree_eq_zero_iff_eq_C.mp (show (F j).totalDegree = 0 by omega)
  have hb : ∀ a : K, a = 0 ∨ a = 1 := by decide
  unfold active
  rw [if_neg (by omega)]
  rcases hb (coeff 0 (F j)) with hz | ho
  · rw [he,hz,map_zero]
  · exact False.elim (hn ⟨j,by rw [he,ho,map_one]⟩)

theorem result (hr : ∀ j, Raw (F j)) (hw : ∀ j, (F j).totalDegree ≤ w)
    (hp : p.totalDegree ≤ D) (hz : Built g z) (hm : p ∈ z)
    (hs : Built b s) (hf : ∀ j, F j ∈ s) (h0 : sub 0 p = 0) (h1 : sub F p = 1)
    (he : ∀ k < w, ∀ h ≤ max 1 w * D, layer F p (k+1) h ≠ layer F p k h → h ≤ k + E) :
    Result F g b w (max 1 w * D) (max 1 E) := by
  by_cases hc : ∃ j, F j = 1
  · obtain ⟨j,hj⟩ := hc
    exact ⟨X (.inr j),.source j,by simp [sub],by simp [sub,hj],by simp,
      s,hs.pad (Nat.le_add_right _ _),hs.free.2.2 _⟩
  obtain ⟨t,r,ht,_,htr,hl,hd,hh⟩ := transport hr hw hp hz hm hs hf h0 he w le_rfl
  rw [active_full hw hc,h1] at hh
  exact ⟨r,hl,hl.vanish,hh,hd.trans (le_max_right _ _),t,ht,htr⟩

end WeightedIPS

open WeightedIPS

theorem solution {n m : Nat} (F : Bank n m) (C : R n m) (s b w D : Nat)
    (hr : ∀ j, Raw (F j)) (hw : ∀ j, (F j).totalDegree ≤ w)
    (hd : C.totalDegree ≤ D)
    (hc : ∃ z, Built s z ∧ C ∈ z) (hf : ∃ t, Built b t ∧ ∀ j, F j ∈ t)
    (h0 : sub 0 C = 0) (h1 : sub F C = 1) : WeightedIPS.Statement F C s b w D := by
  obtain ⟨z,hz,hm⟩ := hc
  obtain ⟨t,ht,hf⟩ := hf
  refine ⟨result hr hw hd hz hm ht hf h0 h1 ?_, fun E he => result hr hw hd hz hm ht hf h0 h1 he⟩
  intro k hk h hh _
  omega

#print axioms solution
