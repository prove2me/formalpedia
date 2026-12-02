-- Prove2me | solution 1 for RAREPricing.Existence.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:38.93127+00:00
-- url     : https://prove2.me/submissions/2249a932-8802-43fa-8bdf-59d6c528fcb8

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_9b.hex_d4.Thm_RAREPricing_Existence_observation_4
import Theorems.hex_a2.hex_b7.Thm_RAREPricing_Existence_lemma_1
import Theorems.hex_c5.hex_f8.Thm_RAREPricing_Existence_lemma_3

section
namespace RAREPricing.Dev.Thm1

open RAREPricing.Existence

variable {n m : ℕ}

lemma bmin_pos (M : Market n m) : 0 < M.bmin := by
  unfold Market.bmin
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin n)).Nonempty) M.b
  rw [hi]; exact M.b_pos i

lemma B_pos (M : Market n m) : 0 < M.totalBudget := by
  unfold Market.totalBudget
  exact Finset.sum_pos (fun i _ => M.b_pos i) ⟨⟨0, M.one_le_n⟩, Finset.mem_univ _⟩

lemma nu_pos (M : Market n m) (s : Setting) : 0 < nu M s := by
  cases s
  · simp [nu]
  · have := M.one_le_n
    simp only [nu]; exact_mod_cast this

lemma beta_pos (M : Market n m) (s : Setting) : 0 < beta M s := by
  cases s
  · exact B_pos M
  · exact bmin_pos M

lemma totalRevA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) :
    totalRevA A p = nu M s * beta M s := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  have h := (observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])
  unfold totalRevA totalRevenue
  have : ∀ j, revenue p (A p) j = nu M s * p j := h.2
  simp_rw [this]
  rw [← Finset.mul_sum, hp.2]

lemma revA_eq (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsAllocationRule M s A)
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) (j : Fin m) :
    revA A j p = nu M s * p j := by
  have hp0 : 0 ≤ p := fun j => hp.1 j
  exact ((observation_4 M s p hp0 (A p) (hA p hp0)).2.1 (by rw [hp.2])).2 j

/-- shares equal `p k / β` with `p` in the simplex gives revenue formula. -/
lemma rev_of_shares (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (p : Fin m → ℝ) (hp : p ∈ scaledSimplex m (beta M s)) (q : Fin m → ℝ)
    (h : ∀ k, revA A k q / totalRevA A q = p k / beta M s) (k : Fin m) :
    revA A k q = p k / beta M s * totalRevA A q := by
  have hβ := beta_pos M s
  have hne : totalRevA A q ≠ 0 := by
    intro h0
    have : ∑ k, p k / beta M s = 0 := by
      rw [← Finset.sum_congr rfl (fun k _ => h k)]
      simp [h0]
    rw [← Finset.sum_div, hp.2, div_self hβ.ne'] at this
    exact one_ne_zero this
  rw [← h k]; field_simp

end RAREPricing.Dev.Thm1

namespace RAREPricing.Existence

open RAREPricing.Dev.Thm1

end RAREPricing.Existence
end

section
namespace RAREPricing.Dev.Lem3

open RAREPricing.Existence RAREPricing.Dev.Thm1

variable {n m : ℕ}

lemma continuousOn_revA (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p}) (j : Fin m) :
    ContinuousOn (fun q => revA A j q) {p | 0 ≤ p} := by
  unfold revA revenue
  apply ContinuousOn.mul
  · exact (continuous_apply j).continuousOn
  · apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hA

lemma continuousOn_totalRevA (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p}) :
    ContinuousOn (fun q => totalRevA A q) {p | 0 ≤ p} := by
  unfold totalRevA totalRevenue
  apply continuousOn_finsetSum
  intro j _
  exact continuousOn_revA A hA j

end RAREPricing.Dev.Lem3

namespace RAREPricing.Existence

open RAREPricing.Dev.Lem3 RAREPricing.Dev.Thm1

end RAREPricing.Existence
end

section
namespace RAREPricing.Dev.Lem4

open RAREPricing.Existence RAREPricing.Dev.Thm1 RAREPricing.Dev.Lem3

variable {n m : ℕ}

lemma simplex_closed (β : ℝ) : IsClosed (scaledSimplex m β) := by
  have h1 : IsClosed {x : Fin m → ℝ | ∀ j, 0 ≤ x j} := by
    have : {x : Fin m → ℝ | ∀ j, 0 ≤ x j} = ⋂ j, {x | 0 ≤ x j} := by ext; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed {x : Fin m → ℝ | ∑ j, x j = β} :=
    isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
  exact h1.inter h2

lemma simplex_compact (β : ℝ) : IsCompact (scaledSimplex m β) := by
  apply (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := fun _ => β)).of_isClosed_subset
    (simplex_closed β)
  intro x hx
  refine ⟨fun j => hx.1 j, fun j => ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j)

/-- The response vector with seller `j`'s price replaced by `max qj (p j)`. -/
def upd (j : Fin m) (qj : ℝ) (x : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  Function.update x.2 j (max qj (x.1 j))

lemma upd_continuous (j : Fin m) (qj : ℝ) : Continuous (upd j qj) := by
  unfold upd
  exact Continuous.update continuous_snd j (continuous_const.max (continuous_apply j |>.comp continuous_fst))

/-- The compact box of pairs `(p, r)`. -/
def Kset (β : ℝ) (L : Fin m → ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  scaledSimplex m β ×ˢ Set.Icc 0 L

lemma Kset_compact (β : ℝ) (L : Fin m → ℝ) : IsCompact (Kset β L) :=
  (simplex_compact β).prod isCompact_Icc

lemma upd_nonneg (β : ℝ) (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) {x} (hx : x ∈ Kset β L) :
    0 ≤ upd j qj x := by
  intro k
  unfold upd
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self]
    exact (hx.1.1 k).trans (le_max_right _ _)
  · simp only [Function.update_of_ne hk]
    exact hx.2.1 k

def Gset (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  ((Kset (beta M s) L ∩ {x | ∀ k, k ≠ j → x.1 k ≤ x.2 k}) ∩
    (Kset (beta M s) L ∩ (fun x => totalRevA A (upd j qj x)) ⁻¹' Set.Ici (nu M s * beta M s))) ∩
    (Kset (beta M s) L ∩
      (fun x => fun k => revA A k (upd j qj x) * beta M s - x.1 k * totalRevA A (upd j qj x)) ⁻¹' {0})

lemma mem_Gset (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) (x : (Fin m → ℝ) × (Fin m → ℝ)) :
    x ∈ Gset M s A L j qj ↔
      x.1 ∈ scaledSimplex m (beta M s) ∧ ((∀ k, 0 ≤ x.2 k) ∧ ∀ k, x.2 k ≤ L k) ∧
      (∀ k, k ≠ j → x.1 k ≤ x.2 k) ∧
      nu M s * beta M s ≤ totalRevA A (upd j qj x) ∧
      ∀ k, revA A k (upd j qj x) * beta M s = x.1 k * totalRevA A (upd j qj x) := by
  simp only [Gset, Kset, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq,
    Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff, Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨_, h4⟩⟩, ⟨_, h5⟩⟩
    refine ⟨h1, h2, h3, h4, fun k => ?_⟩
    have := congrFun h5 k
    simp only [Pi.zero_apply] at this
    linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h1, h2⟩, h4⟩⟩, ⟨⟨h1, h2⟩, ?_⟩⟩
    funext k
    simp only [Pi.zero_apply]
    linarith [h5 k]

lemma Gset_closed (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p})
    (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) : IsClosed (Gset M s A L j qj) := by
  have hK : IsClosed (Kset (beta M s) L) := (Kset_compact _ L).isClosed
  have hmaps : Set.MapsTo (upd j qj) (Kset (beta M s) L) {p | 0 ≤ p} :=
    fun x hx => upd_nonneg _ L j qj hx
  have hcont : ContinuousOn (fun x => totalRevA A (upd j qj x)) (Kset (beta M s) L) :=
    (continuousOn_totalRevA A hA).comp (upd_continuous j qj).continuousOn hmaps
  have hS1 : IsClosed {x : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k, k ≠ j → x.1 k ≤ x.2 k} := by
    have : {x : (Fin m → ℝ) × (Fin m → ℝ) | ∀ k, k ≠ j → x.1 k ≤ x.2 k} =
        ⋂ k, ⋂ (_ : k ≠ j), {x | x.1 k ≤ x.2 k} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply k).comp continuous_fst) ((continuous_apply k).comp continuous_snd)
  refine ((hK.inter hS1).inter (hcont.preimage_isClosed_of_isClosed hK isClosed_Ici)).inter ?_
  apply ContinuousOn.preimage_isClosed_of_isClosed _ hK isClosed_singleton
  apply continuousOn_pi.2
  intro k
  apply ContinuousOn.sub
  · exact ((continuousOn_revA A hA k).comp (upd_continuous j qj).continuousOn hmaps).mul
      continuousOn_const
  · exact (((continuous_apply k).comp continuous_fst).continuousOn).mul hcont

/-- projection: prices for which a response exists. -/
def Fset (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) : Set (Fin m → ℝ) :=
  Prod.fst '' Gset M s A L j qj

lemma Fset_closed (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p})
    (L : Fin m → ℝ) (j : Fin m) (qj : ℝ) : IsClosed (Fset M s A L j qj) := by
  have hc : IsCompact (Gset M s A L j qj) :=
    (Kset_compact (beta M s) L).of_isClosed_subset (Gset_closed M s A hA L j qj)
      (by
        intro x hx
        exact ((mem_Gset M s A L j qj x).1 hx |> fun h => ⟨h.1, h.2.1⟩))
  exact (hc.image continuous_fst).isClosed

def Cset (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) : Set (Fin m → ℝ) :=
  scaledSimplex m (beta M s) ∩ ⋂ qj : ℝ, ⋂ (_ : 0 ≤ qj ∧ qj ≤ L j), Fset M s A L j qj

lemma Cset_closed (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (hA : ContinuousOn A {p | 0 ≤ p}) (L : Fin m → ℝ) (j : Fin m) :
    IsClosed (Cset M s A L j) :=
  (simplex_closed _).inter (isClosed_iInter fun qj => isClosed_iInter fun _ =>
    Fset_closed M s A hA L j qj)

lemma Cset_sub (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) : Cset M s A L j ⊆ scaledSimplex m (beta M s) :=
  Set.inter_subset_left

lemma mem_Cset (M : Market n m) (s : Setting) (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ))
    (L : Fin m → ℝ) (j : Fin m) (p : Fin m → ℝ) :
    p ∈ Cset M s A L j ↔ p ∈ scaledSimplex m (beta M s) ∧
      ∀ qj : ℝ, 0 ≤ qj → qj ≤ L j → ∃ r, (p, r) ∈ Gset M s A L j qj := by
  simp only [Cset, Fset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun qj h0 hL => ?_⟩
    obtain ⟨x, hx, hxp⟩ := h2 qj ⟨h0, hL⟩
    refine ⟨x.2, ?_⟩
    rw [← hxp] at *
    exact hx
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun qj hq => ?_⟩
    obtain ⟨r, hr⟩ := h2 qj hq.1 hq.2
    exact ⟨(p, r), hr, rfl⟩

end RAREPricing.Dev.Lem4

namespace RAREPricing.Existence

open RAREPricing.Dev.Lem4 RAREPricing.Dev.Thm1 RAREPricing.Dev.Lem3

theorem chk_lemma_4 {n m : ℕ} (M : Market n m) (s : Setting)
    (A : (Fin m → ℝ) → (Fin n → Fin m → ℝ)) (hA : IsContinuousAllocationRule M s A)
    (L : Fin m → ℝ) (hL : ∀ j, beta M s ≤ L j) :
    ∃ p ∈ scaledSimplex m (beta M s), ∀ j : Fin m, ∀ qj : ℝ, p j ≤ qj → qj ≤ L j →
      ∃ r : Fin m → ℝ, (∀ k, k ≠ j → p k ≤ r k ∧ r k ≤ L k) ∧
        ∀ k, revA A k (Function.update r j qj) / totalRevA A (Function.update r j qj) =
          p k / beta M s := by
  classical
  have hAr := hA.1
  have hβ := beta_pos M s
  have hν := nu_pos M s
  have hνβ : 0 < nu M s * beta M s := mul_pos hν hβ
  have hLpos : ∀ j, 0 < L j := fun j => hβ.trans_le (hL j)
  have hcover : ∀ x ∈ scaledSimplex m (beta M s), ∃ j, 0 < x j ∧ x ∈ Cset M s A L j := by
    intro x hx
    by_contra hcon
    have hx0 : 0 ≤ x := fun j => hx.1 j
    have hxle : ∀ j, x j ≤ beta M s := fun j => by
      rw [← hx.2]
      exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j)
    have hbad : ∀ j, 0 < x j → ∃ qj : ℝ, 0 ≤ qj ∧ qj ≤ L j ∧
        ∀ r, (x, r) ∉ Gset M s A L j qj := by
      intro j hj
      by_contra h'
      apply hcon
      refine ⟨j, hj, ?_⟩
      rw [mem_Cset]
      refine ⟨hx, fun qj h0 hL' => ?_⟩
      by_contra hno
      apply h'
      exact ⟨qj, h0, hL', fun r hr => hno ⟨r, hr⟩⟩
    choose! qs hq0 hqL hqno using hbad
    let z : Fin m → ℝ := fun j => if 0 < x j then max (qs j) (x j) else 0
    have hTx := totalRevA_eq M s A hAr x hx
    have hz_pos : ∀ j, 0 < x j → x j < z j := by
      intro j hj
      by_contra hle
      have hzj : z j = max (qs j) (x j) := by simp [z, hj]
      have hmax : max (qs j) (x j) = x j := by
        apply le_antisymm
        · rw [← hzj]; exact not_lt.1 hle
        · exact le_max_right _ _
      have hupd : upd j (qs j) (x, x) = x := by
        simp only [upd, hmax]
        exact Function.update_eq_self j x
      apply hqno j hj x
      rw [mem_Gset]
      refine ⟨hx, ⟨hx0, fun k => (hxle k).trans (hL k)⟩, fun k _ => le_rfl, ?_, ?_⟩
      · rw [hupd]; exact hTx.ge
      · intro k
        rw [hupd, hTx, revA_eq M s A hAr x hx k]; ring
    have hz_zero : ∀ j, x j = 0 → z j = 0 := by
      intro j hj
      simp [z, hj]
    have hzL : ∀ k, z k ≤ L k := by
      intro k
      by_cases hk : 0 < x k
      · simp only [z, if_pos hk]
        exact max_le (hqL k hk) ((hxle k).trans (hL k))
      · simp only [z, if_neg hk]; exact (hLpos k).le
    obtain ⟨q, hq1, ⟨i, hi, hqi⟩, ⟨hTle, hTp⟩, hshare⟩ :=
      lemma_3 M s A hA x hx z hz_pos hz_zero
    have hzi : z i = max (qs i) (x i) := by simp [z, hi]
    have hupd : upd i (qs i) (x, q) = q := by
      simp only [upd]
      rw [← hzi, ← hqi]
      exact Function.update_eq_self i q
    have hTq : nu M s * beta M s ≤ totalRevA A q := by rw [← hTp]; exact hTle
    apply hqno i hi q
    rw [mem_Gset]
    refine ⟨hx, ⟨fun k => (hx0 k).trans (hq1 k).1, fun k => (hq1 k).2.trans (hzL k)⟩,
      fun k _ => (hq1 k).1, ?_, ?_⟩
    · rw [hupd]; exact hTq
    · intro k
      rw [hupd]
      have := rev_of_shares M s A x hx q (fun k => (hshare k).1) k
      rw [this]; field_simp
  obtain ⟨p, hp, hpC⟩ := lemma_1 m (by have := M.two_le_m; omega) (beta M s) hβ
    (fun j => Cset M s A L j) (fun j => Cset_sub M s A L j)
    (fun j => Cset_closed M s A hA.2 L j) hcover
  refine ⟨p, hp, ?_⟩
  intro j qj hpq hqL
  obtain ⟨r, hr⟩ := ((mem_Cset M s A L j p).1 (hpC j)).2 qj ((hp.1 j).trans hpq) hqL
  rw [mem_Gset] at hr
  obtain ⟨_, ⟨hr0, hrL⟩, hrp, hT, hmult⟩ := hr
  have hupd : upd j qj (p, r) = Function.update r j qj := by
    simp only [upd, max_eq_left hpq]
  rw [hupd] at hT hmult
  refine ⟨r, fun k hk => ⟨hrp k hk, hrL k⟩, fun k => ?_⟩
  have hTpos : 0 < totalRevA A (Function.update r j qj) := lt_of_lt_of_le hνβ hT
  rw [div_eq_div_iff hTpos.ne' hβ.ne']
  linarith [hmult k]

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_4 := @RAREPricing.Existence.chk_lemma_4
