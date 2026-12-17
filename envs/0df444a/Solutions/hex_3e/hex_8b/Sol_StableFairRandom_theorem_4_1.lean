-- Prove2me | solution 1 for StableFairRandom.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:53:39.096097+00:00
-- url     : https://prove2.me/submissions/19e4655f-eaee-49f5-9b34-f0e8d729e828

import Theorems.hex_db.hex_e3.Thm_StableFairRandom_lemma_B_2
import Theorems.hex_53.hex_fc.Thm_ConstrainedTrading_theorem_2_2_mnat_intersection_hull
import Definitions.hex_25.hex_b3.Def_DiscreteConvex_MConvexSetsB_IntEmbed
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
open StableFairRandom ConstrainedTrading Matrix
open scoped BigOperators
private theorem contact {E T : Type*} [Fintype E] [Fintype T]
    (z : T → E → ℝ) (u : T → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, u t ≤ a + p ⬝ᵥ z t) ∧
      x ∈ convexHull ℝ (z '' {t | u t = a + p ⬝ᵥ z t}) := by
  classical
  let A : Matrix T (Option E) ℝ := fun t => Option.elim' 1 (z t)
  let c : Option E → ℝ := Option.elim' 1 x
  obtain ⟨K, hK⟩ := (Set.finite_range u).bddAbove
  have hp : ∃ s, A *ᵥ s ≤ -u := by
    refine ⟨Pi.single none (-K), fun t => ?_⟩
    change (A t) ⬝ᵥ Pi.single none (-K) ≤ -u t
    simpa [dotProduct, A, Pi.single_apply] using neg_le_neg (hK (Set.mem_range_self t))
  have hd : ∃ l, 0 ≤ l ∧ Aᵀ *ᵥ l = c := by
    obtain ⟨ι, _, w, v, hw, h1, hv, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose t ht using hv
    let l := fun j => ∑ i, if t i = j then w i else 0
    refine ⟨l, fun j => Finset.sum_nonneg fun i _ => by split <;> simp_all, ?_⟩
    funext e
    change ∑ j, A j e * l j = c e
    simp only [l, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    cases e with
    | none => simpa [A, c, Option.elim'] using h1
    | some e =>
      have hh := congrFun hsum e
      simpa [A, c, Option.elim', ht, Finset.sum_apply, mul_comm] using hh
  obtain ⟨s, l, hs, hl, hm, heq, _⟩ := LP.strong_duality_matrix A (-u) c hp hd
  have H (t : T) : u t ≤ -s none + (fun e => -s (some e)) ⬝ᵥ z t := by
    have h := hs t
    change ∑ b, A t b * s b ≤ -u t at h
    rw [Fintype.sum_option] at h
    simp only [A, Option.elim', one_mul] at h
    change u t ≤ -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
  have row (e : Option E) : ∑ t, A t e * l t = c e := congrFun hm e
  have h1 : ∑ t, l t = 1 := by simpa [A, c, Option.elim'] using row none
  have hmean (e : E) : ∑ t, l t * z t e = x e := by
    simpa [A, c, Option.elim', mul_comm] using row (some e)
  have slack (t : T) : 0 ≤ l t * ((-u) t - (A *ᵥ s) t) :=
    mul_nonneg (hl t) (sub_nonneg.mpr (hs t))
  have zero : ∑ t, l t * ((-u) t - (A *ᵥ s) t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change l ⬝ᵥ (-u) - l ⬝ᵥ (A *ᵥ s) = 0
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hm, heq, dotProduct_comm l]
    exact sub_self _
  let S := Finset.univ.filter (fun t => l t ≠ 0)
  refine ⟨-s none, fun e => -s (some e), H, ?_⟩
  have hxsum : ∑ t ∈ S, l t • z t = x := by
    ext e
    rw [← hmean]
    simp only [S, Finset.sum_filter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [← hxsum]
  apply (convex_convexHull ℝ _).sum_mem (t := S) (fun t _ => hl t)
  · rw [← h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => slack t)).mp zero t (Finset.mem_univ t)
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht')
    apply subset_convexHull ℝ _
    refine ⟨t, ?_, rfl⟩
    change -u t = ∑ b, A t b * s b at hh
    rw [Fintype.sum_option] at hh
    simp only [A, Option.elim', one_mul] at hh
    change u t = -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
private theorem hull_lottery {E T : Type*} (B : Set T) (z : T → E → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (z '' B)) :
    ∃ μ : T →₀ ℝ, IsDistribution μ ∧ (∀ t ∈ μ.support, t ∈ B) ∧
      ∀ e, μ.sum (fun t l => l * z t e) = x e := by
  classical
  obtain ⟨ι, _, w, v, hw, h1, hv, heq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose t ht htv using hv
  let weights := Finsupp.equivFunOnFinite.symm w
  let μ := weights.mapDomain t
  have eval (i : ι) : weights i = w i := rfl
  have sum_eq (f : T → ℝ) : μ.sum (fun t l => l * f t) = ∑ i, w i * f (t i) := by
    change (weights.mapDomain t).sum _ = _
    rw [Finsupp.sum_mapDomain_index (h := fun t l => l * f t) (by simp) (by intros; apply add_mul)]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  refine ⟨μ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s
    by_cases h : s ∈ μ.support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact (Finsupp.mapDomain_apply_eq_sum t weights).symm ▸ Finset.sum_nonneg (fun i _ => hw i)
    · exact le_of_eq (Finsupp.notMem_support_iff.mp h).symm
  · simpa using (sum_eq (fun _ => 1)).trans (by simpa using h1)
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact ht i
  · intro e
    rw [sum_eq]
    simpa [htv, Finset.sum_apply] using congrFun heq e
private theorem realval (v : WithBot ℝ) (h : v ≠ ⊥) :
    wbToEReal v = ((v.unbotD 0 : ℝ) : EReal) := by
  lift v to ℝ using h
  rfl

private theorem expected {T : Type*} (w : T →₀ ℝ) (g : T → WithBot ℝ)
    (h : ∀ t ∈ w.support, g t ≠ ⊥) :
    lotteryValue g w = ((w.sum fun t l => l * (g t).unbotD 0 : ℝ) : EReal) := by
  classical
  unfold lotteryValue Finsupp.sum
  have castsum (S : Finset T) (f : T → ℝ) :
      ((∑ t ∈ S, f t : ℝ) : EReal) = ∑ t ∈ S, (f t : EReal) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [ha, EReal.coe_add, ih]
  rw [castsum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only
  rw [realval _ (h t ht), EReal.coe_mul]

private theorem expected_le {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ)
    (hd : ∀ t ∈ w.support, g (p t) ≠ ⊥) :
    ((w.sum fun t l => l * (g (p t)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => w.sum fun t l => l * (p t e : ℝ)) := by
  classical
  let μ := w.mapDomain p
  have sum_eq (f : (E → ℤ) → ℝ) :
      (μ.sum fun z l => l * f z) = w.sum fun t l => l * f (p t) :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)
  have pos (z) (hz : z ∈ μ.support) : 0 < μ z := by
    apply lt_of_le_of_ne _ (Ne.symm (Finsupp.mem_support_iff.mp hz))
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    dsimp [μ]
    rw [Finsupp.mapDomain_apply_eq_sum]
    exact Finset.sum_nonneg fun t _ => hw.1 t
  have hgd (z) (hz : z ∈ μ.support) : g z ≠ ⊥ := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact hd t ht
  apply le_sSup
  refine ⟨μ.support, μ, ⟨pos, ?_, fun e => sum_eq _⟩, ?_⟩
  · exact (by simpa [Finsupp.sum] using (sum_eq (fun _ => 1)) : _ = ∑ t ∈ w.support, w t).trans hw.2
  · rw [← sum_eq (fun z => (g z).unbotD 0), ← expected μ g hgd]
    rfl

open DiscreteConvex.MConvexSetsB
private theorem convexrep_mem {E : Type*} (x : E → ℝ) (S : Finset (E → ℤ))
    (w : (E → ℤ) → ℝ) (hr : IsConvexRep x S w) (B : Set (E → ℤ)) (hb : ↑S ⊆ B) :
    x ∈ convexHull ℝ (IntEmbed B) := by
  have hsum : ∑ t ∈ S, w t • intToReal t = x := by
    ext e
    simpa [Finset.sum_apply, intToReal] using hr.2.2 e
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun t ht => (hr.1 t ht).le) hr.2.1
    (fun t ht => subset_convexHull ℝ _ ⟨t, hb ht, rfl⟩)

private theorem badrep {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (S : Finset (E → ℤ)) (w) (hr : IsConvexRep x S w) (z) (hz : z ∈ S) (hg : g z = ⊥) :
    repValue g S w = ⊥ := by
  classical
  unfold repValue
  rw [← Finset.add_sum_erase _ _ hz, hg]
  simp [WithBot.recBotCoe, EReal.coe_mul_bot_of_pos (hr.1 z hz)]

private theorem mem_dom_hull {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (hx : concaveExt g x ≠ ⊥) : x ∈ convDom g := by
  classical
  by_contra h
  apply hx
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · exact (h (convexrep_mem x S w hr _ hd)).elim
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    exact (badrep g x S w hr t ht hgt).le

private theorem sum_affine {E T : Type*} [Fintype E] (S : Finset T) (w : T → ℝ)
    (z : T → E → ℝ) (a : ℝ) (p x : E → ℝ) (h1 : ∑ t ∈ S, w t = 1)
    (hm : ∀ e, ∑ t ∈ S, w t * z t e = x e) :
    ∑ t ∈ S, w t * (a + p ⬝ᵥ z t) = a + p ⬝ᵥ x := by
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem affine_upper {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p : E → ℝ) (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) (x : E → ℝ) :
    concaveExt g x ≤ ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · let μ := Finsupp.onFinset S (fun t => if t ∈ S then w t else 0) (by aesop)
    have hS : μ.support = S := by
      ext t
      simp only [Finsupp.mem_support_iff]
      by_cases ht : t ∈ S <;> simp [μ, ht, (fun h : t ∈ S => (hr.1 t h).ne')]
    have hw (t) (ht : t ∈ S) : μ t = w t := by simp [μ, ht]
    have hu : lotteryValue g μ = repValue g S w := by
      unfold lotteryValue repValue Finsupp.sum
      rw [hS]
      exact Finset.sum_congr rfl fun t ht => by simp only [hw t ht, wbToEReal]
    rw [← hu, expected μ g (hS ▸ hd), EReal.coe_le_coe_iff]
    unfold Finsupp.sum
    rw [hS, ← sum_affine S w intToReal a p x hr.2.1 hr.2.2]
    apply Finset.sum_le_sum
    intro t ht
    rw [hw t ht]
    exact mul_le_mul_of_nonneg_left ((WithBot.unbotD_le_iff (fun h => ((hd t ht) h).elim)).2 (h t)) (hr.1 t ht).le
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    rw [badrep g x S w hr t ht hgt]
    exact bot_le

private theorem exists_contact {E : Type*} [Fintype E] (q : ℕ) (g : (E → ℤ) → WithBot ℝ)
    (hb : DomInBox q g) (x : E → ℝ) (hx : x ∈ convDom g) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) ∧
      x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)}) := by
  classical
  let D := {t : E → ℤ | g t ≠ ⊥}
  have hfin : D.Finite := (Set.finite_Icc (0 : E → ℤ) (fun _ => (q : ℤ))).subset
    fun t ht => ⟨fun e => (hb t ht e).1, fun e => (hb t ht e).2⟩
  letI := hfin.fintype
  have he : Set.range (fun t : D => intToReal t.1) = intToReal '' D := by ext z; simp [Set.mem_range, Set.mem_image]
  obtain ⟨a, p, hu, hc⟩ := contact (fun t : D => intToReal t.1)
    (fun t => (g t.1).unbotD 0) x (he ▸ hx)
  refine ⟨a, p, ?_, convexHull_mono ?_ hc⟩
  · intro t
    by_cases ht : g t = ⊥
    · simp [ht]
    · obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
      have H := hu ⟨t, ht⟩
      simp only [← hv, WithBot.unbotD_coe] at H
      rw [← hv]
      exact WithBot.coe_le_coe.mpr H
  · rintro _ ⟨⟨t, ht⟩, ht', rfl⟩
    refine ⟨t, ?_, rfl⟩
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
    change (g t).unbotD 0 = a + p ⬝ᵥ intToReal t at ht'
    change g t = ↑(a + p ⬝ᵥ intToReal t)
    rw [← ht', ← hv]
    rfl

private theorem contact_exchange {E : Type*} [Fintype E] [DecidableEq E]
    (g : (E → ℤ) → WithBot ℝ) (hg : MNatConcave g) (a : ℝ) (p : E → ℝ)
    (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) :
    MNatConvexSet {t | g t = ↑(a + p ⬝ᵥ intToReal t)} := by
  intro x hx y hy u hu
  let L (t : E → ℤ) := a + p ⬝ᵥ intToReal t
  change g x = ↑(L x) at hx
  change g y = ↑(L y) at hy
  have transfer (v w : E → ℤ) (hs : ∀ e, x e + y e = v e + w e)
      (he : g x + g y ≤ g v + g w) : g v = ↑(L v) ∧ g w = ↑(L w) := by
    rw [hx, hy, ← WithBot.coe_add] at he
    have hv : g v ≠ ⊥ := by intro hv; simp [hv] at he
    have hw : g w ≠ ⊥ := by intro hw; simp [hw] at he
    obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp hv
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hw
    rw [← hc, ← hd, ← WithBot.coe_add, WithBot.coe_le_coe] at he
    have H (e) : intToReal x e + intToReal y e = intToReal v e + intToReal w e := by
      unfold intToReal
      exact_mod_cast hs e
    have hl : L x + L y = L v + L w := by
      dsimp [L]
      have eq : intToReal x + intToReal y = intToReal v + intToReal w := funext H
      have := congrArg (p ⬝ᵥ ·) eq
      rw [dotProduct_add, dotProduct_add] at this
      linarith
    have hc' : c ≤ L v := WithBot.coe_le_coe.mp (hc ▸ h v)
    have hd' : d ≤ L w := WithBot.coe_le_coe.mp (hd ▸ h w)
    rw [← hc, ← hd]
    exact ⟨congrArg _ (show c = L v by linarith), congrArg _ (show d = L w by linarith)⟩
  rcases hg x y (hx ▸ WithBot.coe_ne_bot) (hy ▸ WithBot.coe_ne_bot) u hu with hm | ⟨v, hv, hm⟩
  · left
    exact transfer _ _ (fun e => by ring) hm
  · exact Or.inr ⟨v, hv, transfer _ _ (fun e => by ring) hm⟩

private theorem contact_value {E T : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (μ : T →₀ ℝ) (hμ : IsDistribution μ) (z : T → E → ℤ)
    (hm : ∀ e, μ.sum (fun t l => l * (z t e : ℝ)) = x e)
    (ht : ∀ t ∈ μ.support, g (z t) = ↑(a + p ⬝ᵥ intToReal (z t))) :
    lotteryValue (fun t => g (z t)) μ = concaveExt g x := by
  have hd (t) (h : t ∈ μ.support) : g (z t) ≠ ⊥ := ht t h ▸ WithBot.coe_ne_bot
  rw [expected μ _ hd]
  have hobj : μ.sum (fun t l => l * (g (z t)).unbotD 0) = a + p ⬝ᵥ x := by
    rw [← sum_affine μ.support μ (fun t => intToReal (z t)) a p x hμ.2 hm]
    exact Finset.sum_congr rfl fun t h => by simp only [ht t h, WithBot.unbotD_coe]
  refine le_antisymm ?_ ?_
  · have H := expected_le μ hμ z g hd
    have eq : (fun e => μ.sum fun t l => l * (z t e : ℝ)) = x := funext hm
    rwa [eq] at H
  · rw [hobj]
    exact affine_upper g a p hu x

private theorem box_hull {E : Type*} [Fintype E] (s : E → ℤ) (x : E → ℝ)
    (hx0 : 0 ≤ x) (hxs : ∀ e, x e ≤ (s e : ℝ)) :
    x ∈ convexHull ℝ (IntEmbed (Set.Icc 0 s)) := by
  classical
  let B (e : E) : Set ℝ := {0, (s e : ℝ)}
  have H : x ∈ convexHull ℝ (Set.univ.pi B) := by
    apply mem_convexHull_pi
    intro i _
    have hi : 0 ≤ (s i : ℝ) := (hx0 i).trans (hxs i)
    rw [show B i = {0, (s i : ℝ)} from rfl, convexHull_pair, segment_eq_Icc hi]
    exact ⟨hx0 i, hxs i⟩
  apply convexHull_mono _ H
  intro z hz
  let t (i : E) : ℤ := if z i = 0 then 0 else s i
  have eq (i : E) : (t i : ℝ) = z i := by
    rcases hz i (Set.mem_univ i) with h | h
    · simp [t, show z i = 0 from h]
    · by_cases hh : z i = 0
      · simp [t, hh]
      · simpa [t, hh] using (show z i = ↑(s i) from h).symm
  have hs (i) : 0 ≤ s i := by exact_mod_cast (show (0 : ℝ) ≤ (s i : ℝ) from (hx0 i).trans (hxs i))
  exact ⟨t, ⟨fun i => by dsimp [t]; split <;> simp [hs], fun i => by dsimp [t]; split <;> simp [hs]⟩, funext eq⟩

private theorem nonneg_box_exchange {E : Type*} [DecidableEq E] (s : E → ℤ) :
    MNatConvexSet (Set.Icc 0 s) := by
  intro x hx y hy u hu
  change y u < x u at hu
  left
  constructor <;> constructor <;> intro e <;>
    have h1 : 0 ≤ x e := hx.1 e <;> have h2 : 0 ≤ y e := hy.1 e <;>
    have h3 := hx.2 e <;> have h4 := hy.2 e <;>
    by_cases he : e = u <;> simp_all [CharVec] <;> omega

private noncomputable def envVal {E : Type*} [Fintype E] (Q : ℕ) (u : (E → ℤ) → WithBot ℝ)
    (s : E → ℤ) : WithBot ℝ := open Classical in
  if InBox Q s then (Finset.Icc 0 s).sup u else ⊥

private theorem env_lower {E : Type*} [Fintype E] {Q : ℕ} (u : (E → ℤ) → WithBot ℝ)
    {s t : E → ℤ} (hs : InBox Q s) (ht : 0 ≤ t) (hts : t ≤ s) :
    u t ≤ envVal Q u s := by
  classical
  rw [envVal, if_pos hs]
  exact Finset.le_sup (Finset.mem_Icc.mpr ⟨ht,hts⟩)

private theorem env_witness {E : Type*} [Fintype E] {Q : ℕ} (u : (E → ℤ) → WithBot ℝ)
    {s : E → ℤ} (hs : InBox Q s) :
    ∃ t, 0 ≤ t ∧ t ≤ s ∧ envVal Q u s = u t := by
  classical
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 s)
    ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,fun e => (hs e).1⟩⟩ u
  exact ⟨t,(Finset.mem_Icc.mp ht).1,(Finset.mem_Icc.mp ht).2, by simpa [envVal,hs] using he⟩

private theorem env_box {E : Type*} [Fintype E] (Q : ℕ) (u : (E → ℤ) → WithBot ℝ) :
    DomInBox Q (envVal Q u) := by
  classical
  intro t ht
  by_contra h
  simp [envVal,h] at ht

private theorem env_mnat {E : Type*} [Fintype E] [DecidableEq E] (Q : ℕ)
    (u : (E → ℤ) → WithBot ℝ) (hu : MNatConcave u) : MNatConcave (envVal Q u) := by
  intro s t hsd htd i hi
  change t i < s i at hi
  have hs := env_box Q u s hsd
  have ht := env_box Q u t htd
  obtain ⟨v,hv0,hvs,HSV⟩ := env_witness u hs
  obtain ⟨w,hw0,hwt,HTW⟩ := env_witness u ht
  have bound (s' t' v' w' : E → ℤ) (hs' : InBox Q s') (ht' : InBox Q t')
      (hv' : 0 ≤ v') (hw' : 0 ≤ w') (hv's : v' ≤ s') (hw't : w' ≤ t')
      (hh : u v + u w ≤ u v' + u w') :
      envVal Q u s + envVal Q u t ≤ envVal Q u s' + envVal Q u t' := by
    rw [HSV,HTW]
    exact hh.trans (add_le_add (env_lower _ hs' hv' hv's) (env_lower _ ht' hw' hw't))
  have S (e) := hs e
  have T' (e) := ht e
  have V (e) : 0 ≤ v e := hv0 e
  have W (e) : 0 ≤ w e := hw0 e
  have VS (e) := hvs e
  have WT (e) := hwt e
  have unbox (a b : E → ℤ) (j : E) (hh : b j < a j) (ha : InBox Q a) (hb : InBox Q b) :
      InBox Q (fun c => a c - CharVec j c) ∧ InBox Q (fun c => b c + CharVec j c) := by
    constructor <;> intro c <;> have h0 := ha c <;> have h1 := hb c <;>
      simp only [CharVec] <;> split_ifs <;> subst_vars <;> omega
  obtain ⟨hsm,htp⟩ := unbox s t i hi hs ht
  by_cases vi : v i < s i
  · left
    apply bound _ _ v w hsm htp hv0 hw0 _ _ le_rfl
    all_goals
      intro c
      have h1 : v c ≤ s c := hvs c
      have h2 : w c ≤ t c := hwt c
      simp only [CharVec,Pi.zero_apply]
      split_ifs <;> subst_vars <;> first | omega | grind only
  have hvi : w i < v i := lt_of_le_of_lt (WT i) (hi.trans_le (le_of_not_gt vi))
  rcases hu v w (HSV ▸ hsd) (HTW ▸ htd) i hvi with H | ⟨j,hj,H⟩
  · left
    apply bound _ _ _ _ hsm htp _ _ _ _ H
    all_goals
      intro c
      have h1 := V c
      have h2 := W c
      have h3 : v c ≤ s c := hvs c
      have h4 : w c ≤ t c := hwt c
      simp only [CharVec,Pi.zero_apply]
      split_ifs <;> subst_vars <;> first | omega | grind only
  · change v j < w j at hj
    have hne : i ≠ j := by rintro rfl; omega
    by_cases hj' : s j < t j
    · right
      refine ⟨j,hj',?_⟩
      have hji : (fun e => s e - CharVec i e) j < (fun e => t e + CharVec i e) j := by
        simpa [CharVec,Ne.symm hne] using hj'
      obtain ⟨htm,hsp⟩ := unbox _ _ j hji htp hsm
      apply bound _ _ _ _ hsp htm _ _ _ _ H
      all_goals
        intro c
        have h1 := V c
        have h2 := W c
        have h3 : v c ≤ s c := hvs c
        have h4 : w c ≤ t c := hwt c
        simp only [CharVec,Pi.zero_apply]
        split_ifs <;> subst_vars <;> first | omega | grind only
    · left
      apply bound _ _ _ _ hsm htp _ _ _ _ H
      all_goals
        intro c
        have h1 := V c
        have h2 := W c
        have h3 : v c ≤ s c := hvs c
        have h4 : w c ≤ t c := hwt c
        simp only [CharVec,Pi.zero_apply]
        split_ifs <;> subst_vars <;> first | omega | grind only
private theorem support_choice {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p b : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ) (π X : E → ℝ)
    (hp : ∀ t ∈ w.support, 0 ≤ p t ∧ p t ≤ b t ∧ g (p t) ≠ ⊥)
    (hb : ∀ e, w.sum (fun t l => l * (b t e : ℝ)) ≤ X e)
    (hu : lotteryValue (fun t => g (p t)) w = concaveExt g π)
    (hc : π ∈ fracChoice g X) (t : T) (ht : t ∈ w.support) :
    p t ∈ detChoice g (b t) := by
  classical
  refine ⟨(hp t ht).1, (hp t ht).2.1, ?_⟩
  intro z hz hzb
  by_contra! hlt
  let r := Function.update p t z
  have hr (s) (hs : s ∈ w.support) : 0 ≤ r s ∧ r s ≤ b s ∧ g (r s) ≠ ⊥ := by
    by_cases h : s = t
    · subst s
      simpa [r] using And.intro hz (And.intro hzb (ne_bot_of_gt hlt))
    · simpa [r, h] using hp s hs
  let ξ : E → ℝ := fun e => w.sum fun s l => l * (r s e : ℝ)
  have hξ : 0 ≤ ξ := fun e => Finset.sum_nonneg fun s hs =>
    mul_nonneg (hw.1 s) (by change (0 : ℝ) ≤ (r s e : ℝ); exact_mod_cast (show (0 : ℤ) ≤ r s e from (hr s hs).1 e))
  have hξ' : ξ ≤ X := fun e => (Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast (hr s hs).2.1 e) (hw.1 s)).trans (hb e)
  have H := (expected_le w hw r g (fun s hs => (hr s hs).2.2)).trans (hc.2.2 ξ hξ hξ')
  rw [← hu, expected _ _ (fun s hs => (hp s hs).2.2)] at H
  apply (not_lt_of_ge (EReal.coe_le_coe_iff.mp H))
  apply Finset.sum_lt_sum
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (hw.1 s)
    by_cases h : s = t
    · subst s
      simpa [r] using WithBot.unbotD_mono (hp t ht).2.2 hlt.le
    · simp [r, h]
  · refine ⟨t, ht, ?_⟩
    apply mul_lt_mul_of_pos_left _ (lt_of_le_of_ne (hw.1 t) (Ne.symm (Finsupp.mem_support_iff.mp ht)))
    simp only [r, Function.update_self]
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (hp t ht).2.2
    obtain ⟨u, hu'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hlt)
    rw [← hv, ← hu'] at hlt ⊢
    exact_mod_cast hlt

private theorem contact_exact {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (hx : x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)})) :
    concaveExt g x = ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  obtain ⟨μ,hμ,hS,hm⟩ := hull_lottery _ intToReal x hx
  have hd (t) (ht : t ∈ μ.support) : g t ≠ ⊥ := hS t ht ▸ WithBot.coe_ne_bot
  rw [← contact_value g a p x hu μ hμ id hm hS]
  change lotteryValue g μ = _
  rw [expected μ g hd]
  congr 1
  rw [← sum_affine μ.support μ intToReal a p x hμ.2 hm]
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [show g t = _ from hS t ht]
  rfl

private theorem positive_slope {E : Type*} [Fintype E] [DecidableEq E] (Q : ℕ) (u : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hQ : ∀ e, x e < (Q : ℝ))
    (hu : ∀ t, envVal Q u t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (hx : x ∈ convexHull ℝ (IntEmbed {t | envVal Q u t = ↑(a + p ⬝ᵥ intToReal t)})) :
    0 ≤ p := by
  classical
  obtain ⟨μ,hμ,hS,hm⟩ := hull_lottery _ intToReal x hx
  intro e
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ μ.support, t e < (Q : ℤ) := by
    by_contra! H
    have hle : (Q : ℝ) ≤ x e := calc
      _ = ∑ t ∈ μ.support, μ t * (Q : ℝ) := by rw [← Finset.sum_mul, show ∑ t ∈ μ.support, μ t = 1 from hμ.2,one_mul]
      _ ≤ _ := (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (show (Q : ℝ) ≤ intToReal t e by unfold intToReal; exact_mod_cast H t ht) (hμ.1 t)).trans (hm e).le
    exact (hQ e).not_ge hle
  have htight : envVal Q u t = ↑(a + p ⬝ᵥ intToReal t) := hS t ht
  have hbox := env_box Q u t (htight ▸ WithBot.coe_ne_bot)
  let t' (i : E) := if i = e then t i + 1 else t i
  have ht' : InBox Q t' := by
    intro i
    have hh := hbox i
    by_cases h : i = e <;> simp_all [t'] <;> omega
  obtain ⟨w,hw0,hwt,hval⟩ := env_witness u hbox
  have hmono : envVal Q u t ≤ envVal Q u t' := hval ▸ env_lower u ht' hw0 (hwt.trans (fun i => by simp [t']; split <;> omega))
  have hco := (WithBot.coe_le_coe.mp (htight ▸ hmono.trans (hu t')))
  have hvec : intToReal t' = intToReal t + Pi.single e (1 : ℝ) := by
    ext i
    by_cases h : i = e <;> simp [h,t',intToReal,Pi.single_eq_of_ne]
  rw [hvec,dotProduct_add] at hco
  simpa [dotProduct,Pi.single_apply] using hco

private theorem cut_choice {E : Type*} [Fintype E] (q : ℕ) (g : (E → ℤ) → WithBot ℝ)
    (h0 : g 0 = 0) (hb : DomInBox q g) (s : E → ℤ) (hs : 0 ≤ s) :
    detChoice g s = detChoice g (s ⊓ fun _ => (q : ℤ)) := by
  classical
  have hz : 0 ≤ s ⊓ fun _ => (q : ℤ) := le_inf hs (fun i => Int.natCast_nonneg q)
  ext t
  constructor
  · rintro ⟨ht,hts,hm⟩
    have hd : g t ≠ ⊥ := by
      intro h
      have := hm 0 le_rfl hs
      simp [h0,h] at this
    exact ⟨ht,le_inf hts (fun e => (hb t hd e).2),fun v hv hv' => hm v hv (hv'.trans inf_le_left)⟩
  · rintro ⟨ht,hts,hm⟩
    refine ⟨ht,hts.trans inf_le_left,fun v hv hvs => ?_⟩
    by_cases hd : g v = ⊥
    · simp [hd]
    · exact hm v hv (le_inf hvs (fun e => (hb v hd e).2))

private theorem int_exact {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (g : (E → ℤ) → WithBot ℝ) (hg : MNatConcave g) (hb : DomInBox q g) (t : E → ℤ) :
    concaveExt g (intToReal t) = wbToEReal (g t) := by
  classical
  have lower : wbToEReal (g t) ≤ concaveExt g (intToReal t) := by
    apply le_sSup
    refine ⟨{t},fun _ => 1,?_,?_⟩ <;> simp [IsConvexRep,intToReal,repValue,wbToEReal]
  by_cases H : concaveExt g (intToReal t) = ⊥
  · rw [H] at lower ⊢
    exact le_antisymm bot_le lower
  obtain ⟨a,p,hm,hc⟩ := exists_contact q g hb _ (mem_dom_hull _ _ H)
  let D := {s | g s = ↑(a + p ⬝ᵥ intToReal s)}
  have hsing : MNatConvexSet ({t} : Set (E → ℤ)) := by
    rintro _ rfl _ rfl e he
    simp [SuppPos] at he
  have hh : intToReal t ∈ convexHull ℝ (IntEmbed (D ∩ {t})) := by
    rw [theorem_2_2_mnat_intersection_hull _ _ (contact_exchange _ hg _ _ hm) hsing]
    exact ⟨hc,subset_convexHull ℝ _ ⟨t,rfl,rfl⟩⟩
  have hD : t ∈ D := by
    by_contra ht
    have hE : D ∩ {t} = ∅ := by ext; simp +contextual [ht]
    simp [hE,IntEmbed] at hh
  rw [contact_exact g a p _ hm hc,show g t = _ from hD]
  rfl

private theorem int_choice {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ)
    (g : (E → ℤ) → WithBot ℝ) (hg : MNatConcave g) (h0 : g 0 = 0) (hb : DomInBox q g)
    (s t : E → ℤ) (hs : 0 ≤ s) :
    t ∈ detChoice g s ↔ intToReal t ∈ fracChoice g (intToReal s) := by
  classical
  have le_cast (u v : E → ℤ) : intToReal u ≤ intToReal v ↔ u ≤ v := by
    simp only [Pi.le_def,intToReal,Int.cast_le]
  have zero : intToReal (0 : E → ℤ) = 0 := by ext; simp [intToReal]
  have vals (u v : WithBot ℝ) : wbToEReal u ≤ wbToEReal v ↔ u ≤ v := by
    cases u using WithBot.recBotCoe <;> cases v using WithBot.recBotCoe <;>
      simp [wbToEReal,WithBot.recBotCoe]
  constructor
  · rintro ⟨ht,hts,hm⟩
    refine ⟨zero ▸ (le_cast _ _).2 ht,(le_cast _ _).2 hts,?_⟩
    intro y hy hys
    rw [int_exact q g hg hb]
    by_cases hbot : concaveExt g y = ⊥
    · simp [hbot]
    obtain ⟨a,p,hu,hc⟩ := exists_contact q g hb y (mem_dom_hull _ _ hbot)
    let D := {w | g w = ↑(a + p ⬝ᵥ intToReal w)}
    have hc' : y ∈ convexHull ℝ (IntEmbed (D ∩ Set.Icc 0 s)) := by
      rw [theorem_2_2_mnat_intersection_hull _ _ (contact_exchange g hg _ _ hu) (nonneg_box_exchange s)]
      exact ⟨hc,box_hull s y hy hys⟩
    obtain ⟨μ,hμ,hS,hmean⟩ := hull_lottery _ intToReal y hc'
    have htd : g t ≠ ⊥ := by intro h; have := hm 0 le_rfl hs; simp [h,h0] at this
    have hd (w) (hw : w ∈ μ.support) : g w ≠ ⊥ := (hS w hw).1 ▸ WithBot.coe_ne_bot
    rw [← contact_value g a p y hu μ hμ id hmean (fun w hw => (hS w hw).1)]
    change lotteryValue g μ ≤ _
    rw [expected μ _ hd,
      realval _ htd,EReal.coe_le_coe_iff]
    calc
      _ ≤ ∑ w ∈ μ.support, μ w * (g t).unbotD 0 := Finset.sum_le_sum fun w hw =>
        mul_le_mul_of_nonneg_left (WithBot.unbotD_mono (hd w hw) (hm w (hS w hw).2.1 (hS w hw).2.2)) (hμ.1 w)
      _ = _ := by rw [← Finset.sum_mul,show ∑ w ∈ μ.support, μ w = 1 from hμ.2,one_mul]
  · rintro ⟨ht,hts,hm⟩
    refine ⟨(le_cast 0 t).1 (zero ▸ ht),(le_cast t s).1 hts,?_⟩
    intro v hv hvs
    have h := hm (intToReal v) (zero ▸ (le_cast _ _).2 hv) ((le_cast _ _).2 hvs)
    rw [int_exact q g hg hb,int_exact q g hg hb] at h
    exact (vals _ _).1 h

private theorem frac_inclusion {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (v u : (E → ℤ) → WithBot ℝ) (hv0 : v 0 = 0) (hu0 : u 0 = 0)
    (hv : MNatConcave v) (hu : MNatConcave u) (hvQ : DomInBox q v) (huQ : DomInBox q u)
    (hdet : ∀ s, InBox q s → detChoice v s = detChoice u s)
    (x : E → ℝ) (hx : 0 ≤ x) : fracChoice v x ⊆ fracChoice u x := by
  classical
  intro z hz
  obtain ⟨K,hK⟩ := (Set.finite_range x).bddAbove
  obtain ⟨Q,hbig⟩ := exists_nat_gt (max K (q : ℝ))
  have hxQ (e) : x e < (Q : ℝ) :=
    lt_of_le_of_lt ((hK (Set.mem_range_self e)).trans (le_max_left ..)) hbig
  have hqQ : q < Q := by exact_mod_cast (lt_of_le_of_lt (le_max_right K (q : ℝ)) hbig)
  have domain (g : (E → ℤ) → WithBot ℝ) (h : DomInBox q g) : DomInBox Q g :=
    fun t ht e => ⟨(h t ht e).1, (h t ht e).2.trans (by exact_mod_cast hqQ.le)⟩
  let U := envVal Q u
  have U0 : U 0 = 0 := by
    have hh : InBox Q (0 : E → ℤ) := fun e => ⟨le_rfl,Int.natCast_nonneg Q⟩
    simp [U,envVal,hh,hu0]
  have hzval : concaveExt v z ≠ ⊥ := by
    intro H
    have hh := hz.2.2 0 le_rfl hx
    have zero : (0 : E → ℝ) = intToReal (0 : E → ℤ) := by ext; simp [intToReal]
    rw [H,zero,int_exact q v hv hvQ,hv0] at hh
    exact (not_le_of_gt (show (⊥ : EReal) < 0 by simp)) hh
  have hxU : x ∈ convDom U := by
    apply convexHull_mono _ (box_hull (fun _ : E => (Q : ℤ)) x hx (fun e => by exact_mod_cast (hxQ e).le))
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨t,?_,rfl⟩
    have h := env_lower u (show InBox Q t from fun e => ⟨ht.1 e,ht.2 e⟩) (show (0 : E → ℤ) ≤ 0 from le_rfl) ht.1
    intro HH
    rw [hu0, show envVal Q u t = ⊥ from HH] at h
    exact (not_le_of_gt (show (⊥ : WithBot ℝ) < 0 by simp)) h
  obtain ⟨a,p,hmajor,hcontact⟩ := exists_contact Q U (env_box Q u) x hxU
  have hpos := positive_slope Q u a p x hxQ hmajor hcontact
  have major (t) : u t ≤ ↑(a + p ⬝ᵥ intToReal t) := by
    by_cases h : u t = ⊥
    · simp [h]
    have ht := domain u huQ t h
    exact (env_lower u ht (fun e => (ht e).1) le_rfl).trans (hmajor t)
  obtain ⟨μ,hμ,hS,hm1,hm2,hvμ,hUμ⟩ := lemma_B_2 Q (hq.trans hqQ) v U hv0 U0 hv
    (env_mnat Q u hu) (domain v hvQ) (env_box Q u) z x hz.1 hz.2.1
    (fun e => (hxQ e).le) (mem_dom_hull v z hzval) hxU
  have H (ps) (ht : ps ∈ μ.support) : ps.1 ∈ detChoice v ps.2 :=
    support_choice μ hμ Prod.fst Prod.snd v z x (fun t ht =>
      ⟨fun e => (hvQ _ (hS t ht).1 e).1,(hS t ht).2.2,(hS t ht).1⟩)
      (fun e => (hm2 e).le) hvμ hz ps ht
  have eq (ps) (ht : ps ∈ μ.support) : u ps.1 = U ps.2 := by
    have hs := env_box Q u ps.2 (hS ps ht).2.1
    have hs0 : 0 ≤ ps.2 := fun e => (hs e).1
    have hch := H ps ht
    rw [cut_choice q v hv0 hvQ _ hs0, hdet (ps.2 ⊓ fun _ => (q : ℤ)) (fun e =>
      ⟨le_min (hs0 e) (Int.natCast_nonneg q),min_le_right ..⟩),
      ← cut_choice q u hu0 huQ _ hs0] at hch
    obtain ⟨w,hw,hws,he⟩ := env_witness u hs
    exact le_antisymm (env_lower u hs hch.1 hch.2.1) (he.le.trans (hch.2.2 w hw hws))
  have hd (ps) (ht : ps ∈ μ.support) : u ps.1 ≠ ⊥ := eq ps ht ▸ (hS ps ht).2.1
  have ub : concaveExt U x ≤ concaveExt u z := by
    rw [← hUμ]
    have hh : lotteryValue (fun t => U t.2) μ = lotteryValue (fun t => u t.1) μ :=
      Finset.sum_congr rfl (fun t ht => by simp only [eq t ht])
    rw [hh,expected _ _ hd]
    have he := expected_le μ hμ Prod.fst u hd
    rwa [show (fun e => μ.sum fun t l => l * (t.1 e : ℝ)) = z from funext hm1] at he
  refine ⟨hz.1,hz.2.1,?_⟩
  intro y _ hy
  apply (affine_upper u a p major y).trans
  apply le_trans _ ub
  rw [contact_exact U a p x hmajor hcontact,EReal.coe_le_coe_iff]
  exact add_le_add_right (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hy e) (hpos e)) a


theorem solution {E : Type*} [Fintype E] [DecidableEq E] (q : ℕ) (hq : 0 < q)
    (v u : (E → ℤ) → WithBot ℝ) (hv0 : v 0 = 0) (hu0 : u 0 = 0)
    (hv : MNatConcave v) (hu : MNatConcave u) (hvQ : DomInBox q v) (huQ : DomInBox q u) :
    (∀ s, InBox q s → detChoice v s = detChoice u s) ↔
      (∀ x : E → ℝ, 0 ≤ x → fracChoice v x = fracChoice u x) := by
  constructor
  · intro h x hx
    exact Set.Subset.antisymm (frac_inclusion q hq v u hv0 hu0 hv hu hvQ huQ h x hx)
      (frac_inclusion q hq u v hu0 hv0 hu hv huQ hvQ (fun s hs => (h s hs).symm) x hx)
  · intro h s hs
    have hs0 : 0 ≤ s := fun e => (hs e).1
    have hs' : 0 ≤ intToReal s := fun e => by
      change (0 : ℝ) ≤ (s e : ℝ)
      exact_mod_cast (hs e).1
    ext t
    rw [int_choice q v hv hv0 hvQ s t hs0,int_choice q u hu hu0 huQ s t hs0,h _ hs']
