-- Prove2me | solution 1 for LaborFisherCE.price_update_preserves_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:15:19.948972+00:00
-- url     : https://prove2.me/submissions/ceb1304a-3491-4a7e-87c9-90c12941c8b7

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset Classical Set

private def best {k} (v : Fin k → ℝ) (l : Fin k) := ∀ t, v t ≤ v l
private def boost {k} (T : Finset (Fin k)) (a : ℝ) (v : Fin k → ℝ) (l : Fin k) :=
  if l ∈ T then a * v l else v l

private lemma boost_cont {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    Continuous (fun a => boost T a v l) := by
  by_cases h : l ∈ T <;> simp [boost,h] <;> fun_prop

private lemma closed_wins {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    IsClosed {a | best (boost T a v) l} := by
  unfold best
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_le (boost_cont T v r) (boost_cont T v l)

private lemma user_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) i l :
    IsMBB M.v (scaleOn S a p) i l ↔ best (boost Sᶜ a (fun r => M.v i r / p r)) l := by
  have H r : M.v i r / scaleOn S a p r * a = boost Sᶜ a (fun r => M.v i r / p r) r := by
    by_cases hr : r ∈ S
    · simp [scaleOn,hr,boost]; field_simp
    · simp [scaleOn,hr,boost,mul_comm]
  simp only [IsMBB,best,← H,mul_le_mul_iff_left₀ ha]

private lemma worker_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (hc : ∀ j l, 0 < M.c j l) (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) j l :
    IsMPB M.c (scaleOn S a p) l j ↔ best (boost S a (fun r => p r / M.c j r)) l := by
  have H r : 0 < scaleOn S a p r := by unfold scaleOn; split <;> first | exact mul_pos ha (hp r) | exact hp r
  have W r : scaleOn S a p r / M.c j r = boost S a (fun r => p r / M.c j r) r := by
    by_cases h : r ∈ S <;> simp [scaleOn,boost,h,mul_div_assoc]
  unfold IsMPB best
  simp only [← W,div_le_div_iff₀ (H _) (H _),div_le_div_iff₀ (hc _ _) (hc _ _)]
  simp [mul_comm]

private lemma protect {k} {T : Finset (Fin k)} {v : Fin k → ℝ} (hn : ∀ l, 0 ≤ v l)
    {a : ℝ} (ha : 1<a) (none : ∀ t, 1<t → t<a → ∀ l, best (boost T t v) l → best v l)
    {l : Fin k} (hw : best v l) (noMove : l ∉ T → ∀ r ∈ T, ¬ best v r) :
    best (boost T a v) l := by
  classical
  intro r
  by_cases hl : l ∈ T
  · by_cases hr : r ∈ T
    · simpa [boost,hl,hr] using mul_le_mul_of_nonneg_left (hw r) (le_trans zero_le_one ha.le)
    · simp [boost,hl,hr]
      nlinarith [hw r,mul_nonneg (sub_nonneg.mpr ha.le) (hn l)]
  · by_cases hr : r ∈ T
    · obtain ⟨q,hq,hmax⟩ := exists_max_image T v ⟨r,hr⟩
      have hlt : v q < v l := lt_of_le_of_ne (hw q) (fun he => noMove hl q hq (fun u => he ▸ hw u))
      simp [boost,hl,hr]
      by_contra! hbad
      have hq' : 0 < v q := by
        by_contra! h
        have hzero := le_antisymm h (hn q)
        nlinarith [mul_le_mul_of_nonneg_left (hmax r hr) (le_trans zero_le_one ha.le),hn l]
      let t := v l / v q
      have ht : 1 < t := (one_lt_div hq').mpr hlt
      have ht' : t < a := (div_lt_iff₀ hq').mpr (hbad.trans_le
        (mul_le_mul_of_nonneg_left (hmax r hr) (le_trans zero_le_one ha.le)))
      have H : t * v q = v l := div_mul_cancel₀ _ hq'.ne'
      apply noMove hl q hq (none t ht ht' q ?_)
      intro u
      by_cases hh : u ∈ T
      · simpa [boost,hh,hq] using mul_le_mul_of_nonneg_left (hmax u hh) (le_trans zero_le_one ht.le)
      · simpa [boost,hh,hq,H] using hw u
    · simpa [boost,hr,hl] using hw r

private lemma scale_one {k} (S : Finset (Fin k)) (p : Fin k → ℝ) : scaleOn S 1 p = p := by
  ext l; simp [scaleOn]

private lemma boost_one {k} (T : Finset (Fin k)) (v : Fin k → ℝ) : boost T 1 v = v := by
  ext l; simp [boost]

theorem solution {n m k} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (s : AlgState n m k) (hp : ∀ l, 0 < s.p l)
    (hb : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l)
    (he : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j)
    (hbs : ¬ ∃ i l r, SpendMoveAvail M s i l r)
    (hes : ¬ ∃ j l r, EarnMoveAvail M s j l r)
    (a : ℝ) (ha : 1<a)
    (hmin : ∀ t, 1<t → t<a → ¬ NewEdge M s.p (scaleOn s.S t s.p)) :
    (∀ i l, 0 < s.b i l → IsMBB M.v (scaleOn s.S a s.p) i l) ∧
    (∀ j l, 0 < s.e j l → IsMPB M.c (scaleOn s.S a s.p) l j) := by
  have hu (i l) : IsMBB M.v s.p i l ↔ best (fun r => M.v i r / s.p r) l := Iff.rfl
  have hw (j l) : IsMPB M.c s.p l j ↔ best (fun r => s.p r / M.c j r) l := by
    simpa [scale_one,boost_one] using worker_wins M s.p hp hA.2.1 s.S 1 one_pos j l
  constructor
  · intro i l h
    apply (user_wins M _ hp _ _ (zero_lt_one.trans ha) _ _).2
    apply protect (fun r => div_nonneg (hM.2.1 i r) (hp r).le) ha _ (hb i l h)
    · intro hl r hr hh
      exact hbs ⟨i,l,r,by simpa using hl,by simpa using hr,h,hh⟩
    · intro t ht ht' r h'
      by_contra hn
      exact hmin t ht ht' (Or.inl ⟨i,r,(user_wins M _ hp _ _ (zero_lt_one.trans ht) _ _).2 h',hn⟩)
  · intro j l h
    apply (worker_wins M _ hp hA.2.1 _ _ (zero_lt_one.trans ha) _ _).2
    apply protect (fun r => div_nonneg (hp r).le (hA.2.1 j r).le) ha _ ((hw j l).1 (he j l h))
    · intro hl r hr hh
      exact hes ⟨j,r,l,hr,hl,h,(hw j r).2 hh⟩
    · intro t ht ht' r h'
      by_contra hn
      exact hmin t ht ht' (Or.inr ⟨r,j,(worker_wins M _ hp hA.2.1 _ _ (zero_lt_one.trans ht) _ _).2 h',
        fun hold => hn ((hw j r).1 hold)⟩)
