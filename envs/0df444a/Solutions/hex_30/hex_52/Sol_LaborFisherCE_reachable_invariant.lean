-- Prove2me | solution 1 for LaborFisherCE.reachable_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:06.478776+00:00
-- url     : https://prove2.me/submissions/1220c3fa-9279-4f79-9e49-dafd2e1602be

import Theorems.hex_02.hex_7a.Thm_LaborFisherCE_price_update_preserves_support
import Definitions.hex_03.hex_d2.Def_LaborFisherCE_Algorithm1Invariant
open LaborFisherCE Finset Classical
private lemma firstMax {k} (hk : 0 < k) (v : Fin k → ℝ) : ∃! l, IsFirstArgmax v l := by
  haveI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨l,_,hl⟩ := exists_max_image univ v univ_nonempty
  let S := univ.filter (fun r => ∀ t, v t ≤ v r)
  have H : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,fun t => hl t (mem_univ _)⟩⟩
  let r := S.min' H
  have hr := (mem_filter.mp (min'_mem S H)).2
  have hfirst : IsFirstArgmax v r := ⟨hr,fun t ht => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  exact ⟨r,hfirst,fun z hz => le_antisymm (hz.2 _ hr) (hfirst.2 _ hz.1)⟩

private lemma firstMin {k} (hk : 0 < k) (v : Fin k → ℝ) : ∃! l, IsFirstArgmin v l := by
  simpa [IsFirstArgmax,IsFirstArgmin] using firstMax hk (fun t => -v t)

private lemma rows {k} {P : Fin k → Prop} (h : ∃! l, P l) (a : ℝ) :
    (∑ l, if P l then a else 0) = a := by
  obtain ⟨l,hl,hu⟩ := h
  have H t : P t ↔ t=l := ⟨hu _,fun he => he ▸ hl⟩
  simp [H]

private def transfer {n k} (z : Fin n → Fin k → ℝ) (i : Fin n) (l r : Fin k) (a : ℝ)
    (j t) := if j=i ∧ t=l then z i l-a else if j=i ∧ t=r then z i r+a else z j t

private lemma tr_repr {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) (j t) :
    transfer z i l r d j t = z j t + (if j=i ∧ t=r then d else 0) -
      (if j=i ∧ t=l then d else 0) := by
  unfold transfer
  split_ifs <;> grind

private lemma tr_row {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) j :
    ∑ t, transfer z i l r d j t = ∑ t, z j t := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : j=i <;> simp [h,sum_add_distrib,sum_sub_distrib]

private lemma tr_col {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) t :
    ∑ j, transfer z i l r d j t = (∑ j, z j t) + (if t=r then d else 0) -
      (if t=l then d else 0) := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : t=r <;> by_cases h' : t=l <;> simp [h,h',hne,hne.symm,sum_add_distrib,sum_sub_distrib]

private lemma tr_nn {n k} {z : Fin n → Fin k → ℝ} (hn : ∀ j t, 0 ≤ z j t) (i l r)
    {d : ℝ} (hd : 0 ≤ d) (hub : d ≤ z i l) j t : 0 ≤ transfer z i l r d j t := by
  unfold transfer
  split_ifs <;> first | exact sub_nonneg.mpr hub | exact add_nonneg (hn _ _) hd | exact hn _ _

private lemma tr_edges {n k} {z : Fin n → Fin k → ℝ} {P : Fin n → Fin k → Prop}
    (hedge : ∀ j t, 0 < z j t → P j t) {i l r d} (hd : 0 ≤ d) (h : P i r) j t
    (hpos : 0 < transfer z i l r d j t) : P j t := by
  unfold transfer at hpos
  split_ifs at hpos with h₁ h₂
  · obtain ⟨rfl,rfl⟩ := h₁
    exact hedge _ _ (by linarith)
  · obtain ⟨rfl,rfl⟩ := h₂
    exact h
  · exact hedge _ _ hpos

private def amount {k} (d bar : Fin k → ℝ) (lam : ℝ) (l) (z : ℝ) :=
  min z (d l - lam*bar l)

private def moved {k} (d : Fin k → ℝ) (l r) (a : ℝ) (t : Fin k) :=
  d t + (if t=r then a else 0) - (if t=l then a else 0)

private lemma surplus_spend {n m k} (s : AlgState n m k) (lam i l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.b i l)
    surplus (spendMove lam s i l r).b (spendMove lam s i l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ j, transfer s.b i l r a j t) - ∑ j, s.e j t = _
  rw [tr_col _ _ _ _ _ hne]
  unfold moved d surplus; ring

private lemma surplus_earn {n m k} (s : AlgState n m k) (lam j l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.e j r)
    surplus (earnMove lam s j l r).b (earnMove lam s j l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ i, s.b i t) - ∑ i, transfer s.e j r l a i t = _
  rw [tr_col _ _ _ _ _ hne.symm]
  unfold moved d surplus; ring

private lemma sum_surplus {n m k} {M : LinearMarket n m k} (hm : M.Standing) {s : AlgState n m k}
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (he : ∀ j, ∑ l, s.e j l = M.E j) :
    ∑ l, surplus s.b s.e l = 0 := by
  simp only [surplus,sum_sub_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin m)))]
  simp_rw [hb,he]
  exact sub_eq_zero.mpr hm.1.2.2.2.2.2

private lemma large_pos {k} (hk : 0 < k) {d : Fin k → ℝ} (hd : ∑ l, d l = 0)
    (hn : ∃ l, d l ≠ 0) {S : Finset (Fin k)} (hs : IsLargeSurplusSet k d S) :
    S.Nonempty ∧ ∀ l ∈ S, 0 < d l := by
  classical
  have hpos : ∃ t, 0 < d t := by
    by_contra! h
    obtain ⟨l,hl⟩ := hn
    exact hl ((sum_eq_zero_iff_of_nonpos (fun t (_ : t ∈ univ) => h t)).mp hd l (mem_univ _))
  obtain ⟨t,ht⟩ := hpos
  have hk' : 1 < k := by
    by_contra! hh
    have h : k = 1 := by omega
    subst k
    simpa [Subsingleton.elim t 0,show d 0 = 0 by simpa using hd] using ht
  obtain ⟨S₀,H,hg,hstop⟩ := hs
  clear hstop
  obtain ⟨r,_,hr⟩ := exists_max_image univ d ⟨t,mem_univ _⟩
  have hstart : S₀.Nonempty ∧ ∀ l ∈ S₀, 0 < d l :=
    ⟨⟨r,(H r).2 (fun l => hr l (mem_univ _))⟩, fun l hl => ht.trans_le ((H l).1 hl t)⟩
  induction hg with
  | refl => exact hstart
  | tail h step ih =>
    obtain ⟨l,_,_,⟨q,hq,hbound⟩,rfl⟩ := step
    refine ⟨insert_nonempty _ _,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · have hfac : 0 < 1 - 1/(k:ℝ) := by
        have H : (1:ℝ)<k := by exact_mod_cast hk'
        exact sub_pos.mpr ((div_lt_one (by positivity)).mpr H)
      exact (mul_pos hfac (ih.2 q hq)).trans_le hbound
    · exact ih.2 _ h
private lemma keep_corridor {k S bar d lam} (hc : @Corridor k S bar d lam) {l r}
    (hl : l ∈ S) (hr : r ∉ S) {a : ℝ} (hpos : 0 ≤ a) (hub : a ≤ d l - lam * bar l)
    (hne : moved d l r a l ≠ lam * bar l) : Corridor S bar (moved d l r a) lam := by
  have hdiff : l ≠ r := fun h => hr (h ▸ hl)
  refine ⟨hc.sum_zero,hc.large,hc.nonempty,hc.pos,?_,?_,?_⟩
  · intro t ht
    have H : t ≠ r := fun h => hr (h ▸ ht)
    by_cases he : t = l
    · subst t
      apply lt_of_le_of_ne _ (Ne.symm hne)
      simp [moved,hdiff]; linarith
    · simpa [moved,H,he] using hc.lower t ht
  · intro t ht
    have H : t ≠ r := fun h => hr (h ▸ ht)
    by_cases he : t = l <;> simp [moved,H,he,hdiff,hdiff.symm] <;> linarith [hc.upper t ht,hc.upper l hl]
  · intro t ht
    have H : t ≠ l := fun h => ht (h ▸ hl)
    by_cases he : t = r <;> simp [moved,he,H,hdiff,hdiff.symm] <;> linarith [hc.outside t ht,hc.outside r hr]

private lemma initialInv {n m k} (M : LinearMarket n m k) (hm : M.Standing) (lam) :
    AlgorithmInvariant M lam (AlgState.init M) := by
  classical
  refine ⟨fun _ => one_pos,?_,?_,?_,?_,?_,?_,fun h => (h rfl).elim,by simp [AlgState.init],by simp [AlgState.init]⟩
  · intro i l; dsimp [AlgState.init]; split <;> first | exact (hm.1.2.2.2.1 _).le | rfl
  · intro j l; dsimp [AlgState.init]; split <;> first | exact (hm.1.2.2.2.2.1 _).le | rfl
  · intro i; exact rows (firstMax hm.1.2.2.1 _) _
  · intro j; exact rows (firstMin hm.1.2.2.1 _) _
  · intro i l h t
    by_cases H : IsFirstArgmax (M.v i) l
    · simpa [AlgState.init] using H.1 t
    · simp [AlgState.init,H] at h
  · intro j l h t
    by_cases H : IsFirstArgmin (M.c j) l
    · simpa [AlgState.init] using H.1 t
    · simp [AlgState.init,H] at h

private lemma stepInv {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : lam < 1) {s s'} (hstep : Step M eps lam s s')
    (h : AlgorithmInvariant M lam s) : AlgorithmInvariant M lam s' := by
  classical
  cases hstep with
  | stop ph _ =>
    exact ⟨h.pp,h.bn,h.en,h.br,h.er,h.bs,h.es,fun _ h => (h rfl).elim,by simp,by simp⟩
  | start S ph high large =>
    have hsum := sum_surplus hm h.br h.er
    obtain ⟨t,ht⟩ := high
    have hn : surplus s.b s.e t ≠ 0 := by intro H; simp [H] at ht; linarith
    obtain ⟨hne,hpos⟩ := large_pos hm.1.2.2.1 hsum ⟨t,hn⟩ large
    exact ⟨h.pp,h.bn,h.en,h.br,h.er,h.bs,h.es,fun _ _ =>
      ⟨hsum,large,hne,hpos,fun t ht => mul_lt_of_lt_one_left (hpos t ht) hlam,fun _ _ => le_rfl,fun _ _ => le_rfl⟩,by simp,by simp⟩
  | spendEnd ph no =>
    exact ⟨h.pp,h.bn,h.en,h.br,h.er,h.bs,h.es,fun _ _ => h.corr (by simp [ph]) (by simp [ph]),fun _ => no,by simp⟩
  | earnEnd ph no =>
    exact ⟨h.pp,h.bn,h.en,h.br,h.er,h.bs,h.es,fun _ _ => h.corr (by simp [ph]) (by simp [ph]),fun _ => h.noSpend (Or.inl ph),fun _ => no⟩
  | price a ph h1 newEdge hm' =>
    obtain ⟨bs,es⟩ := price_update_preserves_support M hm ha s h.pp h.bs h.es (h.noSpend (Or.inr ph)) (h.noEarn ph) a h1 hm'
    refine ⟨?_,h.bn,h.en,h.br,h.er,bs,es,fun _ _ => h.corr (by simp [ph]) (by simp [ph]),by simp,by simp⟩
    intro l; dsimp [scaleOn]; split <;> first | exact mul_pos (zero_lt_one.trans h1) (h.pp _) | exact h.pp _
  | spend i l r ph haveMove =>
    obtain ⟨hl,hr,hpos,hmb⟩ := haveMove
    have hdiff : l ≠ r := fun h => hr (h ▸ hl)
    have hc := h.corr (by simp [ph]) (by simp [ph])
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.b i l)
    have ha0 : 0 ≤ a := le_min hpos.le (sub_nonneg.mpr (hc.lower l hl).le)
    have H := surplus_spend s lam i l r hdiff
    let u := spendMove lam s i l r
    have hp : u.phase = if surplus u.b u.e l = lam*s.Δbar l then Phase.check else Phase.spend := rfl
    refine ⟨h.pp,tr_nn h.bn _ _ _ ha0 (min_le_left ..),h.en,?_,h.er,
      tr_edges h.bs ha0 hmb,h.es,?_,?_,?_⟩
    · intro j; exact (tr_row s.b _ _ _ a hdiff j).trans (h.br j)
    · intro hph _
      have H' : moved d l r a l ≠ lam * s.Δbar l := by
        intro he
        exact hph (hp.trans (if_pos ((congrFun H l).trans he)))
      rw [H]
      exact keep_corridor hc hl hr ha0 (min_le_right ..) H'
    · change u.phase = _ ∨ u.phase = _ → _
      rw [hp]; split <;> simp
    · change u.phase = _ → _
      rw [hp]; split <;> simp
  | earn j l r ph haveMove =>
    obtain ⟨hl,hr,hpos,hmp⟩ := haveMove
    have hdiff : l ≠ r := fun h => hr (h ▸ hl)
    have hc := h.corr (by simp [ph]) (by simp [ph])
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.e j r)
    have ha0 : 0 ≤ a := le_min hpos.le (sub_nonneg.mpr (hc.lower l hl).le)
    have H := surplus_earn s lam j l r hdiff
    let u := earnMove lam s j l r
    have hp : u.phase = if surplus u.b u.e l = lam*s.Δbar l then Phase.check else Phase.earn := rfl
    refine ⟨h.pp,h.bn,tr_nn h.en _ _ _ ha0 (min_le_left ..),h.br,?_,h.bs,
      tr_edges (P := fun j l => IsMPB M.c s.p l j) h.es ha0 hmp,?_,fun _ => h.noSpend (Or.inl ph),?_⟩
    · intro i; exact (tr_row s.e _ _ _ a hdiff.symm i).trans (h.er i)
    · intro hph _
      have H' : moved d l r a l ≠ lam * s.Δbar l := by
        intro he
        exact hph (hp.trans (if_pos ((congrFun H l).trans he)))
      rw [H]
      exact keep_corridor hc hl hr ha0 (min_le_right ..) H'
    · change u.phase = _ → _
      rw [hp]; split <;> simp

theorem solution {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : lam < 1) (s) (hs : Reachable M eps lam s) :
    AlgorithmInvariant M lam s := by
  induction hs with
  | refl => exact initialInv _ hm _
  | tail _ st ih => exact stepInv _ hm ha heps hlam st ih
