-- Prove2me | solution 1 for BoundInfo.eq_I_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:12:50.720811+00:00
-- url     : https://prove2.me/submissions/7890eb89-54d3-4cd7-8153-7c7c95cf7616

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

open BoundInfo

namespace A4F1

open Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The (unnormalized) mutual information of a nonnegative matrix, in nats. -/
noncomputable def gm (N : X × Y → ℝ) : ℝ :=
  ∑ x, negMulLog (∑ y, N (x, y)) + ∑ y, negMulLog (∑ x, N (x, y)) - ∑ p, negMulLog (N p) -
    negMulLog (∑ p, N p)

/-- The product law `r(x) c(y) / T`. -/
noncomputable def qm (N : X × Y → ℝ) (p : X × Y) : ℝ :=
  (∑ y, N (p.1, y)) * (∑ x, N (x, p.2)) / ∑ q, N q

lemma row_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ y, N (p.1, y) :=
  Finset.single_le_sum (f := fun y => N (p.1, y)) (fun y _ => hN _) (Finset.mem_univ p.2)

lemma col_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ x, N (x, p.2) :=
  Finset.single_le_sum (f := fun x => N (x, p.2)) (fun x _ => hN _) (Finset.mem_univ p.1)

lemma tot_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ q, N q :=
  Finset.single_le_sum (fun q _ => hN q) (Finset.mem_univ p)

lemma sum_rows (N : X × Y → ℝ) : ∑ x, ∑ y, N (x, y) = ∑ q, N q := by
  rw [Fintype.sum_prod_type]

lemma sum_cols (N : X × Y → ℝ) : ∑ y, ∑ x, N (x, y) = ∑ q, N q := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma qm_nonneg (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : 0 ≤ qm N p := by
  unfold qm
  apply div_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => hN _))
    (Finset.sum_nonneg (fun _ _ => hN _))) (Finset.sum_nonneg (fun _ _ => hN _))

lemma qm_pos (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) (hp : 0 < N p) : 0 < qm N p := by
  unfold qm
  have h1 := lt_of_lt_of_le hp (row_le N hN p)
  have h2 := lt_of_lt_of_le hp (col_le N hN p)
  have h3 := lt_of_lt_of_le hp (tot_le N hN p)
  positivity

lemma sum_qm (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) : ∑ p, qm N p = ∑ q, N q := by
  unfold qm
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, sum_rows, sum_cols]
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun q _ => hN q) : (0 : ℝ) ≤ ∑ q, N q) with h | h
  · rw [← h]; simp
  · field_simp

/-- Gibbs form of `gm`. -/
lemma gm_eq (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) :
    gm N = ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) := by
  have hterm : ∀ p : X × Y, N p * Real.log (qm N p) =
      N p * Real.log (∑ y, N (p.1, y)) + N p * Real.log (∑ x, N (x, p.2)) -
        N p * Real.log (∑ q, N q) := by
    intro p
    by_cases hp : N p = 0
    · simp [hp]
    · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
      have h1 := lt_of_lt_of_le hNp (row_le N hN p)
      have h2 := lt_of_lt_of_le hNp (col_le N hN p)
      have h3 := lt_of_lt_of_le hNp (tot_le N hN p)
      unfold qm
      rw [Real.log_div (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  have h1 : ∑ p : X × Y, N p * Real.log (∑ y, N (p.1, y)) =
      ∑ x, (∑ y, N (x, y)) * Real.log (∑ y, N (x, y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only
    rw [← Finset.sum_mul]
  have h2 : ∑ p : X × Y, N p * Real.log (∑ x, N (x, p.2)) =
      ∑ y, (∑ x, N (x, y)) * Real.log (∑ x, N (x, y)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only
    rw [← Finset.sum_mul]
  have h3 : ∑ p : X × Y, N p * Real.log (∑ q, N q) = (∑ q, N q) * Real.log (∑ q, N q) := by
    rw [← Finset.sum_mul]
  have hsplit : ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) =
      ∑ p, N p * Real.log (N p) - ∑ p, N p * Real.log (qm N p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit, Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, h2, h3]
  unfold gm
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

lemma key_ineq (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) :
    N p * (Real.log (qm N p) - Real.log (N p)) ≤ qm N p - N p := by
  by_cases hp : N p = 0
  · rw [hp, zero_mul, sub_zero]; exact qm_nonneg N hN p
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
    have hq := qm_pos N hN p hNp
    have h := Real.log_le_sub_one_of_pos (div_pos hq hNp)
    rw [Real.log_div hq.ne' hNp.ne'] at h
    have := mul_le_mul_of_nonneg_left h hNp.le
    have e : N p * (qm N p / N p - 1) = qm N p - N p := by field_simp
    linarith

lemma gm_nonneg (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) : 0 ≤ gm N := by
  rw [gm_eq N hN]
  have h := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => key_ineq N hN p)
  rw [Finset.sum_sub_distrib, sum_qm N hN, sub_self] at h
  have : ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) =
      -∑ p, N p * (Real.log (qm N p) - Real.log (N p)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this]
  linarith

lemma gm_zero (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (h0 : gm N = 0) :
    ∀ p, N p * (∑ q, N q) = (∑ y, N (p.1, y)) * (∑ x, N (x, p.2)) := by
  have hT0 : 0 ≤ ∑ q, N q := Finset.sum_nonneg (fun q _ => hN q)
  -- every term of the Gibbs inequality is an equality
  have hsum : ∑ p, ((qm N p - N p) - N p * (Real.log (qm N p) - Real.log (N p))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_qm N hN, sub_self, zero_sub]
    have : ∑ p, N p * (Real.log (qm N p) - Real.log (N p)) = -gm N := by
      rw [gm_eq N hN, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [this, h0, neg_zero, neg_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ Finset.univ) =>
    sub_nonneg.mpr (key_ineq N hN p))).mp hsum
  intro p
  have hp := hterm p (Finset.mem_univ p)
  by_cases hNp0 : N p = 0
  · simp only [hNp0, zero_mul, sub_zero] at hp
    -- `qm N p = 0`
    rcases eq_or_lt_of_le hT0 with hT | hT
    · have hall : ∀ q, N q = 0 := by
        intro q
        have := tot_le N hN q
        linarith [hN q]
      simp [hall]
    · unfold qm at hp
      rw [div_eq_zero_iff] at hp
      rcases hp with hp | hp
      · rw [hNp0, zero_mul, hp]
      · exact absurd hp hT.ne'
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hNp0)
    have hq := qm_pos N hN p hNp
    have hT : 0 < ∑ q, N q := lt_of_lt_of_le hNp (tot_le N hN p)
    -- `qm N p = N p`
    have heq : qm N p = N p := by
      by_contra hne
      have hratio : qm N p / N p ≠ 1 := by
        intro h1
        apply hne
        rw [div_eq_one_iff_eq hNp.ne'] at h1
        exact h1
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq hNp) hratio
      rw [Real.log_div hq.ne' hNp.ne'] at hlt
      have := mul_lt_mul_of_pos_left hlt hNp
      have e : N p * (qm N p / N p - 1) = qm N p - N p := by field_simp
      linarith
    unfold qm at heq
    field_simp at heq
    linarith

lemma gm_of_indep (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p)
    (hind : ∀ p, N p * (∑ q, N q) = (∑ y, N (p.1, y)) * (∑ x, N (x, p.2))) : gm N = 0 := by
  rw [gm_eq N hN]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : N p = 0
  · rw [hp, zero_mul]
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
    have hT : 0 < ∑ q, N q := lt_of_lt_of_le hNp (tot_le N hN p)
    have : qm N p = N p := by
      unfold qm
      rw [← hind p]
      field_simp
    rw [this, sub_self, mul_zero]

lemma gm_smul (N : X × Y → ℝ) (t : ℝ) : gm (fun p => t * N p) = t * gm N := by
  unfold gm
  simp only [← Finset.mul_sum, Real.negMulLog_mul]
  have hr := sum_rows N
  have hc := sum_cols N
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr, hc]
  ring

lemma gm_zero_fun : gm (fun _ : X × Y => (0 : ℝ)) = 0 := by
  have := gm_smul (fun _ : X × Y => (1 : ℝ)) 0
  simp only [zero_mul] at this
  rw [this]

lemma entropy_mul_log {α : Type*} [Fintype α] (f : α → ℝ) :
    entropy f * Real.log 2 = ∑ a, negMulLog (f a) := by
  unfold entropy
  rw [← Finset.sum_div]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

lemma cmi_eq {W : Type*} [Fintype W] (p : X × Y × W → ℝ) :
    condMutualInfo p * Real.log 2 = ∑ w, gm (fun xy : X × Y => p (xy.1, xy.2, w)) := by
  unfold condMutualInfo
  rw [sub_mul, sub_mul, add_mul, entropy_mul_log, entropy_mul_log, entropy_mul_log,
    entropy_mul_log]
  unfold gm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ ac : X × W, negMulLog (∑ b, p (ac.1, b, ac.2)) =
      ∑ w, ∑ x, negMulLog (∑ y, p (x, y, w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e2 : ∑ bc : Y × W, negMulLog (∑ a, p (a, bc.1, bc.2)) =
      ∑ w, ∑ y, negMulLog (∑ x, p (x, y, w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e3 : ∑ q : X × Y × W, negMulLog (p q) =
      ∑ w, ∑ xy : X × Y, negMulLog (p (xy.1, xy.2, w)) := by
    simp only [Fintype.sum_prod_type]
    calc ∑ x, ∑ y, ∑ w, negMulLog (p (x, y, w))
        = ∑ x, ∑ w, ∑ y, negMulLog (p (x, y, w)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ w, ∑ x, ∑ y, negMulLog (p (x, y, w)) := Finset.sum_comm
  have e4 : ∑ c : W, negMulLog (∑ a, ∑ b, p (a, b, c)) =
      ∑ w, negMulLog (∑ xy : X × Y, p (xy.1, xy.2, w)) := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2, e3, e4]

end A4F1

namespace A4F1b

open Real A4F1

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The mixture of the slices of `P` with weights `u`. -/
noncomputable def Mix (P : X × Y × Z → ℝ) (u : Z → ℝ) : X × Y → ℝ :=
  fun xy => ∑ z, u z * P (xy.1, xy.2, z)

noncomputable def Gf (P : X × Y × Z → ℝ) (u : Z → ℝ) : ℝ := gm (Mix P u)

def Sset (P : X × Y × Z → ℝ) : Set ((Z → ℝ) × ℝ) := (fun u => (u, Gf P u)) '' stdSimplex ℝ Z

noncomputable def slice {W : Type*} (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) (w : W) : X × Y → ℝ :=
  fun xy => degrade P κ (xy.1, xy.2, w)

lemma cmi_degrade {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) :
    condMutualInfo (degrade P κ) * Real.log 2 = ∑ w, gm (slice P κ w) :=
  cmi_eq _

lemma slice_nonneg {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (hP : ∀ q, 0 ≤ P q)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) (w : W) : ∀ xy, 0 ≤ slice P κ w xy := by
  intro xy
  unfold slice degrade
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hP _) ((hκ z).1 w))

lemma cmi_nonneg {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (hP : ∀ q, 0 ≤ P q)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) : 0 ≤ condMutualInfo (degrade P κ) := by
  have h := cmi_degrade P κ
  have hs : 0 ≤ ∑ w, gm (slice P κ w) :=
    Finset.sum_nonneg (fun w _ => gm_nonneg _ (slice_nonneg P hP κ hκ w))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  push Not at hneg
  have : condMutualInfo (degrade P κ) * Real.log 2 < 0 := mul_neg_of_neg_of_pos hneg hlog
  linarith

lemma slice_eq_smul_mix {W : Type*} (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) (w : W) (t : ℝ)
    (ht : t ≠ 0) : slice P κ w = fun xy => t * Mix P (fun z => κ z w / t) xy := by
  funext xy
  unfold slice degrade Mix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  field_simp

/-- Each channel gives a point of the convex hull of `Sset P`. -/
lemma pt_mem (P : X × Y × Z → ℝ) (hZ : 0 < Fintype.card Z) {k : ℕ} (κ : Z → Fin k → ℝ)
    (hκ : IsChannel κ) :
    ((fun _ => (1 : ℝ) / Fintype.card Z),
      condMutualInfo (degrade P κ) * Real.log 2 / Fintype.card Z) ∈ convexHull ℝ (Sset P) := by
  have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  set t : Fin k → ℝ := fun j => ∑ z, κ z j with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => Finset.sum_nonneg (fun z _ => (hκ z).1 j)
  have hκle : ∀ z j, κ z j ≤ t j := fun z j =>
    Finset.single_le_sum (f := fun z => κ z j) (fun z _ => (hκ z).1 j) (Finset.mem_univ z)
  set u0 : Z → ℝ := fun _ => 1 / Fintype.card Z with hu0
  have hu0mem : u0 ∈ stdSimplex ℝ Z := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [hu0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  set u : Fin k → Z → ℝ := fun j => if t j = 0 then u0 else fun z => κ z j / t j with hu
  have humem : ∀ j, u j ∈ stdSimplex ℝ Z := by
    intro j
    by_cases hj : t j = 0
    · simp only [hu, if_pos hj]; exact hu0mem
    · simp only [hu, if_neg hj]
      have htj : 0 < t j := lt_of_le_of_ne (ht0 j) (Ne.symm hj)
      refine ⟨fun z => div_nonneg ((hκ z).1 j) htj.le, ?_⟩
      rw [← Finset.sum_div]
      exact div_self hj
  have hsumt : ∑ j, t j = Fintype.card Z := by
    simp only [ht]
    rw [Finset.sum_comm]
    simp [fun z => (hκ z).2]
  rw [convexHull_eq]
  refine ⟨Fin k, Finset.univ, fun j => t j / Fintype.card Z, fun j => (u j, Gf P (u j)),
    fun j _ => div_nonneg (ht0 j) hZr.le, ?_, fun j _ => ⟨u j, humem j, rfl⟩, ?_⟩
  · rw [← Finset.sum_div, hsumt, div_self hZr.ne']
  · rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, hsumt, div_self hZr.ne'])]
    ext
    · -- first component
      rename_i z
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have : ∀ j, t j / Fintype.card Z * u j z = κ z j / Fintype.card Z := by
        intro j
        by_cases hj : t j = 0
        · have hκ0 : κ z j = 0 := le_antisymm (hj ▸ hκle z j) ((hκ z).1 j)
          simp [hj, hκ0]
        · simp only [hu, if_neg hj]
          field_simp
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, (hκ z).2]
    · -- second component
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [cmi_degrade, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : t j = 0
      · have hsl : slice P κ j = fun _ => 0 := by
          funext xy
          unfold slice degrade
          apply Finset.sum_eq_zero
          intro z _
          have hκ0 : κ z j = 0 := le_antisymm (hj ▸ hκle z j) ((hκ z).1 j)
          rw [hκ0, mul_zero]
        rw [hsl, gm_zero_fun, hj]
        simp
      · simp only [hu, if_neg hj]
        rw [slice_eq_smul_mix P κ j (t j) hj, gm_smul]
        unfold Gf
        field_simp

/-- Carathéodory: a point of the hull is realised by a channel with `|Z| + 2` outputs. -/
lemma reduce (P : X × Y × Z → ℝ) (hZ : 0 < Fintype.card Z) (v : ℝ)
    (hv : ((fun _ => (1 : ℝ) / Fintype.card Z), v) ∈ convexHull ℝ (Sset P)) :
    ∃ κ' : Z → Fin (Fintype.card Z + 2) → ℝ, IsChannel κ' ∧
      condMutualInfo (degrade P κ') * Real.log 2 = Fintype.card Z * v := by
  have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  obtain ⟨ι, hι, zz, ww, hrange, hai, hwpos, hwsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  have hcard : Fintype.card ι ≤ Fintype.card Z + 2 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range zz)) ≤
        Module.finrank ℝ ((Z → ℝ) × ℝ) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h2
    omega
  -- the points
  have hpt : ∀ i, ∃ u ∈ stdSimplex ℝ Z, (u, Gf P u) = zz i := fun i => hrange ⟨i, rfl⟩
  choose u hu hzu using hpt
  set e : ι → Fin (Fintype.card Z + 2) := fun i => Fin.castLE hcard (Fintype.equivFin ι i)
    with he
  have heinj : Function.Injective e := by
    intro i j hij
    simp only [he] at hij
    exact (Fintype.equivFin ι).injective (Fin.castLE_injective hcard hij)
  have hfst : ∀ z, ∑ i, ww i * u i z = 1 / Fintype.card Z := by
    intro z
    have := congrArg (fun x : (Z → ℝ) × ℝ => x.1 z) hcomb
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hzu i]
  have hsnd : ∑ i, ww i * Gf P (u i) = v := by
    have := congrArg (fun x : (Z → ℝ) × ℝ => x.2) hcomb
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hzu i]
  set κ' : Z → Fin (Fintype.card Z + 2) → ℝ := fun z j =>
    ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * u i z else 0 with hκ'
  refine ⟨κ', ?_, ?_⟩
  · intro z
    refine ⟨fun j => Finset.sum_nonneg (fun i _ => ?_), ?_⟩
    · split_ifs
      · exact mul_nonneg (mul_nonneg hZr.le (hwpos i).le) ((hu i).1 z)
      · exact le_refl 0
    · simp only [hκ']
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hfst z]
      field_simp
  · rw [cmi_degrade]
    -- the slices
    have hslice : ∀ j, slice P κ' j = fun xy =>
        ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy else 0 := by
      intro j
      funext xy
      simp only [slice, degrade, hκ', Mix]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · refine Finset.sum_congr rfl (fun z _ => ?_)
        ring
      · simp
    have hgm : ∀ j, gm (slice P κ' j) =
        ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Gf P (u i) else 0 := by
      intro j
      rw [hslice j]
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i0, hi0⟩ := hj
        have h1 : (fun xy => ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy
            else 0) = fun xy => ((Fintype.card Z : ℝ) * ww i0) * Mix P (u i0) xy := by
          funext xy
          rw [Finset.sum_eq_single i0]
          · rw [if_pos hi0]
          · intro i _ hne
            rw [if_neg]
            intro h
            exact hne (heinj (h.trans hi0.symm))
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [h1, gm_smul, Finset.sum_eq_single i0]
        · rw [if_pos hi0]; unfold Gf; ring
        · intro i _ hne
          rw [if_neg]
          intro h
          exact hne (heinj (h.trans hi0.symm))
        · intro h; exact absurd (Finset.mem_univ i0) h
      · push Not at hj
        have h1 : (fun xy => ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy
            else 0) = fun _ => 0 := by
          funext xy
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg (hj i)]
        rw [h1, gm_zero_fun]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (hj i)]
    rw [Finset.sum_congr rfl (fun j _ => hgm j), Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hsnd]

end A4F1b


open A4F1 A4F1b in
theorem f1_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP0 : ∀ q, 0 ≤ P q) : 0 ≤ intrinsicInfo P := by
  unfold intrinsicInfo
  refine le_iInf (fun k => le_iInf (fun κ => le_iInf (fun hκ => ?_)))
  exact_mod_cast cmi_nonneg P hP0 κ hκ

open A4F1 A4F1b in
theorem f1_forward {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP0 : ∀ q, 0 ≤ P q) (hZ : 0 < Fintype.card Z)
    (h0 : intrinsicInfo P = 0) :
    ∃ (k : ℕ) (κ : Z → Fin k → ℝ), IsChannel κ ∧ CondIndep (degrade P κ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the compact set of channels with `|Z| + 2` outputs
  have hcomp : IsCompact {κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hset : {κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ} =
          ⋂ z, ((⋂ j, {κ : Z → Fin (Fintype.card Z + 2) → ℝ | 0 ≤ κ z j}) ∩
            {κ | ∑ j, κ z j = 1}) := by
        ext κ
        simp only [Set.mem_setOf_eq, IsChannel, Set.mem_iInter, Set.mem_inter_iff]
      rw [hset]
      refine isClosed_iInter (fun z => IsClosed.inter
        (isClosed_iInter (fun j => isClosed_le continuous_const (by fun_prop)))
        (isClosed_eq (by fun_prop) continuous_const))
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun κ hκ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun z =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_))
      have h1 := (hκ z).1 j
      have h2 : κ z j ≤ ∑ j', κ z j' :=
        Finset.single_le_sum (f := fun j' => κ z j') (fun j' _ => (hκ z).1 j') (Finset.mem_univ j)
      rw [(hκ z).2] at h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have hne : ({κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ}).Nonempty := by
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun z => ⟨fun j => ?_, ?_⟩⟩
    · dsimp only
      split_ifs <;> norm_num
    · simp
  have hcont : Continuous (fun κ : Z → Fin (Fintype.card Z + 2) → ℝ =>
      condMutualInfo (degrade P κ)) := by
    unfold condMutualInfo entropy degrade
    fun_prop
  obtain ⟨κs, hκs, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hzero : condMutualInfo (degrade P κs) = 0 := by
    by_contra hne0
    have hpos : 0 < condMutualInfo (degrade P κs) :=
      lt_of_le_of_ne (cmi_nonneg P hP0 κs hκs) (Ne.symm hne0)
    have hlt0 : intrinsicInfo P < ((condMutualInfo (degrade P κs) : ℝ) : EReal) := by
      rw [h0]; exact_mod_cast hpos
    unfold intrinsicInfo at hlt0
    rw [iInf_lt_iff] at hlt0
    obtain ⟨k, hk⟩ := hlt0
    rw [iInf_lt_iff] at hk
    obtain ⟨κ, hκ⟩ := hk
    rw [iInf_lt_iff] at hκ
    obtain ⟨hκc, hlt⟩ := hκ
    have hlt' : condMutualInfo (degrade P κ) < condMutualInfo (degrade P κs) := by
      exact_mod_cast hlt
    obtain ⟨κ', hκ'c, hκ'v⟩ := reduce P hZ _ (pt_mem P hZ κ hκc)
    have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
    have heq : condMutualInfo (degrade P κ') = condMutualInfo (degrade P κ) := by
      have h2 : condMutualInfo (degrade P κ') * Real.log 2 =
          condMutualInfo (degrade P κ) * Real.log 2 := by
        rw [hκ'v]; field_simp
      exact mul_right_cancel₀ hlog.ne' h2
    have hle := hmin hκ'c
    simp only [Set.mem_setOf_eq] at hle
    linarith
  refine ⟨Fintype.card Z + 2, κs, hκs, ?_⟩
  have hsum : ∑ w, gm (slice P κs w) = 0 := by rw [← cmi_degrade, hzero, zero_mul]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => gm_nonneg _ (slice_nonneg P hP0 κs hκs w))).mp hsum
  intro a b c
  have h := gm_zero _ (slice_nonneg P hP0 κs hκs c) (hall c (Finset.mem_univ c)) (a, b)
  simp only [slice] at h
  rw [Fintype.sum_prod_type] at h
  exact h


namespace A4SK

open Real A4F1 A4F1b

lemma entropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    entropy (fun a => p (e a)) = entropy p := by
  unfold entropy
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma cmi_nonneg' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p : A × B × C → ℝ)
    (hp : ∀ q, 0 ≤ p q) : 0 ≤ condMutualInfo p := by
  have h := cmi_eq p
  have hs : 0 ≤ ∑ w, gm (fun xy : A × B => p (xy.1, xy.2, w)) :=
    Finset.sum_nonneg (fun w _ => gm_nonneg _ (fun xy => hp _))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  push Not at hneg
  have : condMutualInfo p * Real.log 2 < 0 := mul_neg_of_neg_of_pos hneg hlog
  linarith

lemma cmi_zero_of_indep {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p : A × B × C → ℝ)
    (hp : ∀ q, 0 ≤ p q) (hind : CondIndep p) : condMutualInfo p = 0 := by
  have h := cmi_eq p
  have hs : ∑ w, gm (fun xy : A × B => p (xy.1, xy.2, w)) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    apply gm_of_indep _ (fun xy => hp _)
    intro q
    have := hind q.1 q.2 w
    rw [Fintype.sum_prod_type]
    exact this
  rw [hs] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_eq_zero.mp h).resolve_right hlog.ne'

/-- A crude Fano inequality, in bits. -/
lemma fano {K : ℕ} (hK : 0 < K) (r : Fin K × Fin K → ℝ) (hr : ∀ q, 0 ≤ r q) :
    entropy r - entropy (fun b => ∑ a, r (a, b)) ≤
      (∑ q, r q) + (∑ q, if q.1 ≠ q.2 then r q else 0) * Real.logb 2 K := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set rB : Fin K → ℝ := fun b => ∑ a, r (a, b) with hrB
  set c : Fin K × Fin K → ℝ := fun q => if q.1 = q.2 then 1 / 2 + 1 / (2 * K) else 1 / (2 * K)
    with hc
  have hcpos : ∀ q, 0 < c q := by
    intro q; simp only [hc]; split_ifs <;> positivity
  have hrB_le : ∀ q : Fin K × Fin K, r q ≤ rB q.2 := by
    intro q
    exact Finset.single_le_sum (f := fun a => r (a, q.2)) (fun a _ => hr _) (Finset.mem_univ q.1)
  set qq : Fin K × Fin K → ℝ := fun q => rB q.2 * c q with hqq
  -- Gibbs
  have hgibbs : ∀ q, r q * (Real.log (qq q) - Real.log (r q)) ≤ qq q - r q := by
    intro q
    by_cases h0 : r q = 0
    · rw [h0, zero_mul, sub_zero]
      exact mul_nonneg (le_trans (hr q) (hrB_le q)) (hcpos q).le
    · have hrq : 0 < r q := lt_of_le_of_ne (hr q) (Ne.symm h0)
      have hq : 0 < qq q := mul_pos (lt_of_lt_of_le hrq (hrB_le q)) (hcpos q)
      have h := Real.log_le_sub_one_of_pos (div_pos hq hrq)
      rw [Real.log_div hq.ne' hrq.ne'] at h
      have := mul_le_mul_of_nonneg_left h hrq.le
      have e : r q * (qq q / r q - 1) = qq q - r q := by field_simp
      linarith
  have hsumc : ∀ b : Fin K, ∑ a, c (a, b) = 1 := by
    intro b
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h1 : (Finset.univ.filter (fun a : Fin K => (a, b).1 = (a, b).2)) = {b} := by
      ext a; simp
    have h2 : (Finset.univ.filter (fun a : Fin K => ¬ (a, b).1 = (a, b).2)).card = K - 1 := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K))) (fun a : Fin K => (a, b).1 = (a, b).2)
      rw [h1, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h1, h2, Finset.card_singleton, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp
    ring
  have hsumq : ∑ q, qq q = ∑ q, r q := by
    simp only [hqq]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only
    rw [show ∑ q : Fin K × Fin K, r q = ∑ b, rB b by
      rw [Fintype.sum_prod_type, Finset.sum_comm]]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.mul_sum, hsumc b, mul_one]
  have hG : ∑ q, r q * (Real.log (qq q) - Real.log (r q)) ≤ 0 := by
    have := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hgibbs q)
    rw [Finset.sum_sub_distrib, hsumq, sub_self] at this
    exact this
  -- split `log qq`
  have hsplit : ∀ q, r q * Real.log (qq q) = r q * Real.log (rB q.2) + r q * Real.log (c q) := by
    intro q
    by_cases h0 : r q = 0
    · simp [h0]
    · have hrq : 0 < r q := lt_of_le_of_ne (hr q) (Ne.symm h0)
      rw [Real.log_mul (lt_of_lt_of_le hrq (hrB_le q)).ne' (hcpos q).ne']
      ring
  have hB : ∑ q : Fin K × Fin K, r q * Real.log (rB q.2) = ∑ b, rB b * Real.log (rB b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [hrB]
    rw [← Finset.sum_mul]
  -- bound on `-log c`
  have hc_bound : ∀ q, r q * (-Real.log (c q)) ≤
      r q * Real.log 2 + (if q.1 ≠ q.2 then r q else 0) * Real.log K := by
    intro q
    simp only [hc]
    by_cases hq : q.1 = q.2
    · rw [if_pos hq, if_neg (not_not.mpr hq), zero_mul, add_zero]
      apply mul_le_mul_of_nonneg_left _ (hr q)
      have h1 : (1 : ℝ) / 2 ≤ 1 / 2 + 1 / (2 * K) := by
        have : (0 : ℝ) ≤ 1 / (2 * K) := by positivity
        linarith
      have h2 := Real.log_le_log (by norm_num) h1
      rw [one_div, Real.log_inv] at h2
      linarith
    · rw [if_neg hq, if_pos hq]
      rw [one_div, Real.log_inv, neg_neg, Real.log_mul (by norm_num) hKr.ne']
      ring_nf
      exact le_refl _
  have hcsum := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hc_bound q)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hcsum
  -- entropies in nats
  have hH1 : entropy r * Real.log 2 = -∑ q, r q * Real.log (r q) := by
    rw [entropy_mul_log]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  have hH2 : entropy rB * Real.log 2 = -∑ b, rB b * Real.log (rB b) := by
    rw [entropy_mul_log]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  have key : (entropy r - entropy rB) * Real.log 2 ≤
      (∑ q, r q) * Real.log 2 + (∑ q, if q.1 ≠ q.2 then r q else 0) * Real.log K := by
    rw [sub_mul, hH1, hH2]
    have e1 : ∑ q, r q * (Real.log (qq q) - Real.log (r q)) =
        ∑ b, rB b * Real.log (rB b) + ∑ q, r q * Real.log (c q) - ∑ q, r q * Real.log (r q) := by
      rw [← hB, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [mul_sub, hsplit q]
    have e2 : ∑ q, r q * (-Real.log (c q)) = -∑ q, r q * Real.log (c q) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    rw [e1] at hG
    rw [e2] at hcsum
    linarith
  rw [Real.logb]
  have : (entropy r - entropy rB) ≤
      ((∑ q, r q) * Real.log 2 + (∑ q, if q.1 ≠ q.2 then r q else 0) * Real.log K) / Real.log 2 :=
    (le_div_iff₀ hlog).mpr key
  calc entropy r - entropy rB ≤ _ := this
    _ = (∑ q, r q) + (∑ q, if q.1 ≠ q.2 then r q else 0) * (Real.log K / Real.log 2) := by
      field_simp

/-- Data processing for mutual information. -/
lemma dpi {A E E' : Type*} [Fintype A] [Fintype E] [Fintype E'] (p : A × E → ℝ)
    (hp : ∀ q, 0 ≤ p q) (Kc : E → E' → ℝ) (hK : IsChannel Kc) :
    mutualInfo (pushChannel p Kc) ≤ mutualInfo p := by
  set t1 : A × E' × E → ℝ := fun q => p (q.1, q.2.2) * Kc q.2.2 q.2.1 with ht1def
  set t2 : A × E × E' → ℝ := fun q => p (q.1, q.2.1) * Kc q.2.1 q.2.2 with ht2def
  have ht1 : ∀ q, 0 ≤ t1 q := fun q => mul_nonneg (hp _) ((hK _).1 _)
  have ht2 : ∀ q, 0 ≤ t2 q := fun q => mul_nonneg (hp _) ((hK _).1 _)
  have hK1 : ∀ e, ∑ e'', Kc e e'' = 1 := fun e => (hK e).2
  have hind1 : CondIndep t1 := by
    intro a e' e
    simp only [ht1def]
    have h1 : ∑ a', ∑ e'', p (a', e) * Kc e e'' = ∑ a', p (a', e) := by
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [← Finset.mul_sum, hK1, mul_one]
    have h2 : ∑ e'', p (a, e) * Kc e e'' = p (a, e) := by rw [← Finset.mul_sum, hK1, mul_one]
    have h3 : ∑ a', p (a', e) * Kc e e' = (∑ a', p (a', e)) * Kc e e' := by rw [Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  have c1 := cmi_zero_of_indep t1 ht1 hind1
  have c2 := cmi_nonneg' t2 ht2
  unfold condMutualInfo at c1 c2
  have m1 : (fun ac : A × E => ∑ e', t1 (ac.1, e', ac.2)) = p := by
    funext ac
    simp only [ht1def]
    rw [← Finset.mul_sum, hK1, mul_one]
  have m2 : (fun c : E => ∑ a, ∑ e', t1 (a, e', c)) = fun e => ∑ a, p (a, e) := by
    funext c
    simp only [ht1def]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, hK1, mul_one]
  have m3 : (fun ac : A × E' => ∑ e, t2 (ac.1, e, ac.2)) = pushChannel p Kc := by
    funext ac
    simp only [ht2def, pushChannel]
  have m4 : (fun c : E' => ∑ a, ∑ e, t2 (a, e, c)) = fun e' => ∑ a, pushChannel p Kc (a, e') := by
    funext c
    simp only [ht2def, pushChannel]
  have m5 : entropy (fun bc : E × E' => ∑ a, t2 (a, bc.1, bc.2)) =
      entropy (fun bc : E' × E => ∑ a, t1 (a, bc.1, bc.2)) := by
    rw [← entropy_equiv (Equiv.prodComm E E') (fun bc : E' × E => ∑ a, t1 (a, bc.1, bc.2))]
    rfl
  have m6 : entropy t2 = entropy t1 := by
    rw [← entropy_equiv ((Equiv.refl A).prodCongr (Equiv.prodComm E E')) t1]
    rfl
  have m7 : (fun a => ∑ e', pushChannel p Kc (a, e')) = fun a => ∑ e, p (a, e) := by
    funext a
    simp only [pushChannel]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.mul_sum, hK1, mul_one]
  rw [m1, m2] at c1
  rw [m3, m4, m5, m6] at c2
  unfold mutualInfo
  rw [m7]
  linarith

/-- Key entropy bound for a conditionally independent pair of keys. -/
lemma core {K : ℕ} (hK : 0 < K) {E : Type*} [Fintype E] (r : Fin K × Fin K × E → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hind : CondIndep r) :
    entropy (fun a => ∑ b, ∑ e, r (a, b, e)) ≤
      mutualInfo (fun q : Fin K × E => ∑ b, r (q.1, b, q.2)) + (∑ q, r q) +
        (∑ q, if q.1 ≠ q.2.1 then r q else 0) * Real.logb 2 K := by
  have c1 := cmi_zero_of_indep r hr hind
  set r' : Fin K × E × Fin K → ℝ := fun q => r (q.1, q.2.2, q.2.1) with hr'def
  have c2 := cmi_nonneg' r' (fun q => hr _)
  set rAB : Fin K × Fin K → ℝ := fun q => ∑ e, r (q.1, q.2, e) with hrABdef
  have hf := fano hK rAB (fun q => Finset.sum_nonneg (fun e _ => hr _))
  unfold condMutualInfo at c1 c2
  unfold mutualInfo
  -- identify marginals
  have e1 : (fun a => ∑ e, ∑ b, r (a, b, e)) = fun a => ∑ b, ∑ e, r (a, b, e) := by
    funext a; rw [Finset.sum_comm]
  have e2 : (fun e => ∑ a, ∑ b, r (a, b, e)) = fun c => ∑ a, ∑ b, r (a, b, c) := rfl
  have e3 : (fun ac : Fin K × Fin K => ∑ e, r' (ac.1, e, ac.2)) = rAB := by
    funext ac; rfl
  have e4 : entropy (fun bc : E × Fin K => ∑ a, r' (a, bc.1, bc.2)) =
      entropy (fun bc : Fin K × E => ∑ a, r (a, bc.1, bc.2)) := by
    rw [← entropy_equiv (Equiv.prodComm E (Fin K)) (fun bc : Fin K × E => ∑ a, r (a, bc.1, bc.2))]
    rfl
  have e5 : entropy r' = entropy r := by
    rw [← entropy_equiv ((Equiv.refl (Fin K)).prodCongr (Equiv.prodComm E (Fin K))) r]
    rfl
  have e6 : (fun c : Fin K => ∑ a, ∑ e, r' (a, e, c)) = fun b => ∑ a, rAB (a, b) := by
    funext c; rfl
  have e7 : ∑ q, rAB q = ∑ q, r q := by
    simp only [hrABdef]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
  have e8 : (∑ q : Fin K × Fin K, if q.1 ≠ q.2 then rAB q else 0) =
      ∑ q : Fin K × Fin K × E, if q.1 ≠ q.2.1 then r q else 0 := by
    simp only [hrABdef]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> simp
  rw [e3, e4, e5, e6] at c2
  rw [e7, e8] at hf
  rw [e1]
  linarith

lemma prefix_eq {R M : ℕ} (t t' : Fin R → Fin M) (i : ℕ)
    (h : ∀ j : Fin R, (j : ℕ) < i → t j = t' j) : transcriptPrefix t i = transcriptPrefix t' i := by
  unfold transcriptPrefix
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hj : j < R := by simp at h1; omega
    have hji : j < i := by simp at h1; omega
    exact h ⟨j, hj⟩ hji

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma produces_unique {n : ℕ} (pr : KeyProtocol X Y n) {xs : Fin n → X} {ys : Fin n → Y}
    {ra : Fin pr.a} {rb : Fin pr.b} {t t' : Fin pr.rounds → Fin pr.M}
    (h1 : pr.Produces xs ys ra rb t) (h2 : pr.Produces xs ys ra rb t') : t = t' := by
  have key : ∀ m : ℕ, ∀ i : Fin pr.rounds, (i : ℕ) < m → t i = t' i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases him : (i : ℕ) < m
      · exact ih i him
      · have hpre : transcriptPrefix t i = transcriptPrefix t' i :=
          prefix_eq t t' i (fun j hj => ih j (by omega))
        rw [h1 i, h2 i, hpre]
  funext i
  exact key (i + 1) i (by omega)

/-- `Produces` splits into Alice's and Bob's consistency conditions. -/
lemma produces_iff {n : ℕ} (pr : KeyProtocol X Y n) (xs : Fin n → X) (ys : Fin n → Y)
    (ra : Fin pr.a) (rb : Fin pr.b) (t : Fin pr.rounds → Fin pr.M) :
    pr.Produces xs ys ra rb t ↔
      (∀ i : Fin pr.rounds, Even (i : ℕ) → t i = pr.msgA i xs ra (transcriptPrefix t i)) ∧
      (∀ i : Fin pr.rounds, ¬ Even (i : ℕ) → t i = pr.msgB i ys rb (transcriptPrefix t i)) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i; rw [if_pos hi] at this; exact this
    · have := h i; rw [if_neg hi] at this; exact this
  · rintro ⟨hA, hB⟩ i
    by_cases hi : Even (i : ℕ)
    · rw [if_pos hi]; exact hA i hi
    · rw [if_neg hi]; exact hB i hi

/-- Factorisation of a conditionally independent law. -/
lemma factor_of_indep {W : Type*} [Fintype W] (Q : X × Y × W → ℝ) (hQ : ∀ q, 0 ≤ Q q)
    (hind : CondIndep Q) :
    ∃ f : X → W → ℝ, ∃ g : Y → W → ℝ, (∀ x w, 0 ≤ f x w) ∧ (∀ y w, 0 ≤ g y w) ∧
      ∀ x y w, Q (x, y, w) = f x w * g y w := by
  refine ⟨fun x w => (∑ y, Q (x, y, w)) / (∑ x', ∑ y', Q (x', y', w)),
    fun y w => ∑ x, Q (x, y, w), fun x w => ?_, fun y w => ?_, fun x y w => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => hQ _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hQ _)))
  · exact Finset.sum_nonneg (fun _ _ => hQ _)
  · dsimp only
    have h := hind x y w
    by_cases hT : ∑ x', ∑ y', Q (x', y', w) = 0
    · rw [hT, div_zero, zero_mul]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => hQ (a, b, w)))).mp hT x (Finset.mem_univ x)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hQ (x, b, w))).mp h1 y
        (Finset.mem_univ y)
    · field_simp
      linarith

lemma ind_and (P1 P2 : Prop) [Decidable P1] [Decidable P2] :
    (if P1 ∧ P2 then (1 : ℝ) else 0) = (if P1 then 1 else 0) * (if P2 then 1 else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h1, h2]

/-- The protocol law over a conditionally independent source is a product. -/
lemma law_factor {W : Type*} [Fintype W] {n : ℕ} (pr : KeyProtocol X Y n) (Q : X × Y × W → ℝ)
    (hQ : ∀ q, 0 ≤ Q q) (hind : CondIndep Q) (hA : ∀ r, 0 ≤ pr.pA r) (hB : ∀ r, 0 ≤ pr.pB r) :
    ∃ U V : Fin pr.K → (Fin n → W) × (Fin pr.rounds → Fin pr.M) → ℝ,
      (∀ k e, 0 ≤ U k e) ∧ (∀ k e, 0 ≤ V k e) ∧
        ∀ ka kb e, pr.law Q ((ka, kb), e) = U ka e * V kb e := by
  obtain ⟨f, g, hf, hg, hfg⟩ := factor_of_indep Q hQ hind
  refine ⟨fun ka e => ∑ xs : Fin n → X, ∑ ra : Fin pr.a, (∏ i, f (xs i) (e.1 i)) * pr.pA ra *
      (if (∀ i : Fin pr.rounds, Even (i : ℕ) → e.2 i = pr.msgA i xs ra (transcriptPrefix e.2 i)) ∧
        pr.keyA xs ra e.2 = ka then 1 else 0),
    fun kb e => ∑ ys : Fin n → Y, ∑ rb : Fin pr.b, (∏ i, g (ys i) (e.1 i)) * pr.pB rb *
      (if (∀ i : Fin pr.rounds, ¬ Even (i : ℕ) → e.2 i = pr.msgB i ys rb (transcriptPrefix e.2 i)) ∧
        pr.keyB ys rb e.2 = kb then 1 else 0), ?_, ?_, ?_⟩
  · intro k e
    refine Finset.sum_nonneg (fun xs _ => Finset.sum_nonneg (fun ra _ => ?_))
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => hf _ _)) (hA ra)) ?_
    split_ifs <;> norm_num
  · intro k e
    refine Finset.sum_nonneg (fun ys _ => Finset.sum_nonneg (fun rb _ => ?_))
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => hg _ _)) (hB rb)) ?_
    split_ifs <;> norm_num
  · intro ka kb e
    unfold KeyProtocol.law
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun xs _ => Finset.sum_congr rfl (fun ys _ => ?_))
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun ra _ => Finset.sum_congr rfl (fun rb _ => ?_))
    have hprod : ∏ i, Q (xs i, ys i, e.1 i) = (∏ i, f (xs i) (e.1 i)) * ∏ i, g (ys i) (e.1 i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hfg _ _ _)
    have hiff : (pr.Produces xs ys ra rb e.2 ∧ pr.keyA xs ra e.2 = ka ∧ pr.keyB ys rb e.2 = kb) ↔
        (((∀ i : Fin pr.rounds, Even (i : ℕ) → e.2 i = pr.msgA i xs ra (transcriptPrefix e.2 i)) ∧
          pr.keyA xs ra e.2 = ka) ∧
        ((∀ i : Fin pr.rounds, ¬ Even (i : ℕ) → e.2 i = pr.msgB i ys rb (transcriptPrefix e.2 i)) ∧
          pr.keyB ys rb e.2 = kb)) := by
      rw [produces_iff]
      tauto
    rw [hprod, if_congr hiff rfl rfl, ind_and]
    ring

lemma law_degrade {Z W : Type*} [Fintype Z] [Fintype W] {n : ℕ} (pr : KeyProtocol X Y n)
    (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) (ka kb : Fin pr.K) (ws : Fin n → W)
    (t : Fin pr.rounds → Fin pr.M) :
    pr.law (degrade P κ) ((ka, kb), (ws, t)) =
      ∑ zs : Fin n → Z, pr.law P ((ka, kb), (zs, t)) * ∏ i, κ (zs i) (ws i) := by
  unfold KeyProtocol.law degrade
  simp only [Fintype.prod_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun xs _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ys _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ra _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun rb _ => ?_)
  refine Finset.sum_congr rfl (fun zs _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

lemma sum_prod_channel {Z W : Type*} [Fintype Z] [Fintype W] {n : ℕ} (κ : Z → W → ℝ)
    (hκ : IsChannel κ) (zs : Fin n → Z) : ∑ ws : Fin n → W, ∏ i, κ (zs i) (ws i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => (hκ (zs i)).2)

lemma sum_prod_law {Z : Type*} [Fintype Z] {n : ℕ} (P : X × Y × Z → ℝ) (hP : IsLaw P) :
    ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∑ zs : Fin n → Z, ∏ i, P (xs i, ys i, zs i) = 1 := by
  have h3 : ∀ xs : Fin n → X, ∀ ys : Fin n → Y,
      ∑ zs : Fin n → Z, ∏ i, P (xs i, ys i, zs i) = ∏ i, ∑ z, P (xs i, ys i, z) := by
    intro xs ys; rw [Fintype.prod_sum]
  simp only [h3]
  have h2 : ∀ xs : Fin n → X,
      ∑ ys : Fin n → Y, ∏ i, ∑ z, P (xs i, ys i, z) = ∏ i, ∑ y, ∑ z, P (xs i, y, z) := by
    intro xs; rw [Fintype.prod_sum]
  simp only [h2]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : X) => ∑ y, ∑ z, P (v, y, z))]
  apply Finset.prod_eq_one
  intro i _
  rw [← hP.2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fintype.sum_prod_type]

lemma total_le_one {Z : Type*} [Fintype Z] {n : ℕ} (pr : KeyProtocol X Y n)
    (P : X × Y × Z → ℝ) (hP : IsLaw P) (hv : pr.IsValid) : ∑ q, pr.law P q ≤ 1 := by
  obtain ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, hK⟩ := hv
  have hI : ∀ (xs : Fin n → X) (ys : Fin n → Y) (ra : Fin pr.a) (rb : Fin pr.b),
      ∑ kk : Fin pr.K × Fin pr.K, ∑ t : Fin pr.rounds → Fin pr.M,
        (if pr.Produces xs ys ra rb t ∧ pr.keyA xs ra t = kk.1 ∧ pr.keyB ys rb t = kk.2
          then (1 : ℝ) else 0) ≤ 1 := by
    intro xs ys ra rb
    rw [Finset.sum_comm]
    have h1 : ∀ t : Fin pr.rounds → Fin pr.M, ∑ kk : Fin pr.K × Fin pr.K,
        (if pr.Produces xs ys ra rb t ∧ pr.keyA xs ra t = kk.1 ∧ pr.keyB ys rb t = kk.2
          then (1 : ℝ) else 0) = if pr.Produces xs ys ra rb t then 1 else 0 := by
      intro t
      by_cases hp : pr.Produces xs ys ra rb t
      · rw [if_pos hp, Finset.sum_eq_single (pr.keyA xs ra t, pr.keyB ys rb t)]
        · rw [if_pos ⟨hp, rfl, rfl⟩]
        · intro kk _ hne
          rw [if_neg]
          rintro ⟨_, h1, h2⟩
          exact hne (Prod.ext h1.symm h2.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hp]
        exact Finset.sum_eq_zero (fun kk _ => by rw [if_neg (fun h => hp h.1)])
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_boole]
    have hc : (Finset.univ.filter (fun t => pr.Produces xs ys ra rb t)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t1 ht1 t2 ht2
      exact produces_unique pr (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
    exact_mod_cast hc
  unfold KeyProtocol.law
  rw [Finset.sum_comm]
  have step : ∀ xs : Fin n → X, ∑ q : (Fin pr.K × Fin pr.K) × (Fin n → Z) × (Fin pr.rounds → Fin pr.M),
      ∑ ys : Fin n → Y, ∑ ra : Fin pr.a, ∑ rb : Fin pr.b,
        (∏ i, P (xs i, ys i, q.2.1 i)) * pr.pA ra * pr.pB rb *
          (if pr.Produces xs ys ra rb q.2.2 ∧ pr.keyA xs ra q.2.2 = q.1.1 ∧
            pr.keyB ys rb q.2.2 = q.1.2 then 1 else 0) ≤
      ∑ ys : Fin n → Y, ∑ ra : Fin pr.a, ∑ rb : Fin pr.b, pr.pA ra * pr.pB rb *
        ∑ zs : Fin n → Z, ∏ i, P (xs i, ys i, zs i) := by
    intro xs
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun ys _ => ?_)
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun ra _ => ?_)
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun rb _ => ?_)
    conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    have hpos : 0 ≤ pr.pA ra * pr.pB rb := mul_nonneg (hA0 ra) (hB0 rb)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun zs _ => ?_)
    have hPz : 0 ≤ ∏ i, P (xs i, ys i, zs i) := Finset.prod_nonneg (fun i _ => hP.1 _)
    have e : ∑ t : Fin pr.rounds → Fin pr.M, ∑ kk : Fin pr.K × Fin pr.K,
        (∏ i, P (xs i, ys i, (kk, (zs, t)).2.1 i)) * pr.pA ra * pr.pB rb *
          (if pr.Produces xs ys ra rb (kk, (zs, t)).2.2 ∧ pr.keyA xs ra (kk, (zs, t)).2.2 = (kk, (zs, t)).1.1 ∧
            pr.keyB ys rb (kk, (zs, t)).2.2 = (kk, (zs, t)).1.2 then 1 else 0) =
        (pr.pA ra * pr.pB rb * ∏ i, P (xs i, ys i, zs i)) *
          ∑ kk : Fin pr.K × Fin pr.K, ∑ t : Fin pr.rounds → Fin pr.M,
            (if pr.Produces xs ys ra rb t ∧ pr.keyA xs ra t = kk.1 ∧ pr.keyB ys rb t = kk.2
              then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin pr.K × Fin pr.K))), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun kk _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hI xs ys ra rb) (mul_nonneg hpos hPz)
    linarith
  calc _ ≤ ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∑ ra : Fin pr.a, ∑ rb : Fin pr.b,
        pr.pA ra * pr.pB rb * ∑ zs : Fin n → Z, ∏ i, P (xs i, ys i, zs i) :=
        Finset.sum_le_sum (fun xs _ => step xs)
    _ = (∑ ra, pr.pA ra) * (∑ rb, pr.pB rb) *
        ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∑ zs : Fin n → Z, ∏ i, P (xs i, ys i, zs i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun xs _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ys _ => ?_)
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun ra _ => ?_)
        rw [Finset.sum_mul]
    _ = 1 := by rw [hA1, hB1, sum_prod_law P hP]; ring

lemma marg_lemma {Z W T : Type*} [Fintype Z] [Fintype W] [Fintype T] {n : ℕ} (κ : Z → W → ℝ)
    (hκ : IsChannel κ) (F : (Fin n → Z) → T → ℝ) :
    ∑ e : (Fin n → W) × T, ∑ zs : Fin n → Z, F zs e.2 * ∏ i, κ (zs i) (e.1 i) =
      ∑ e : (Fin n → Z) × T, F e.1 e.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → W))) (t := (Finset.univ : Finset T))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Z))) (t := (Finset.univ : Finset T))]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun zs _ => ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_prod_channel κ hκ zs, mul_one]

lemma law_nonneg {Z : Type*} [Fintype Z] {n : ℕ} (pr : KeyProtocol X Y n) (P : X × Y × Z → ℝ)
    (hP : ∀ q, 0 ≤ P q) (hA : ∀ r, 0 ≤ pr.pA r) (hB : ∀ r, 0 ≤ pr.pB r) (w) : 0 ≤ pr.law P w := by
  unfold KeyProtocol.law
  refine Finset.sum_nonneg (fun xs _ => Finset.sum_nonneg (fun ys _ =>
    Finset.sum_nonneg (fun ra _ => Finset.sum_nonneg (fun rb _ => ?_))))
  refine mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => hP _)) (hA ra))
    (hB rb)) ?_
  split_ifs <;> norm_num

/-- The entropy bound for a single protocol. -/
lemma protocol_bound {Z W : Type*} [Fintype Z] [Fintype W] {n : ℕ} (pr : KeyProtocol X Y n)
    (P : X × Y × Z → ℝ) (hP : IsLaw P) (κ : Z → W → ℝ) (hκ : IsChannel κ)
    (hind : CondIndep (degrade P κ)) (hv : pr.IsValid) :
    entropy (pr.keyLawA P) ≤ pr.leakage P + 1 + pr.errorProb P * Real.logb 2 pr.K := by
  obtain ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, hK⟩ := hv
  have hQ : ∀ q, 0 ≤ degrade P κ q :=
    fun q => Finset.sum_nonneg (fun z _ => mul_nonneg (hP.1 _) ((hκ z).1 _))
  obtain ⟨U, V, hU, hV, hUV⟩ := law_factor pr (degrade P κ) hQ hind hA0 hB0
  obtain ⟨r, hrdef⟩ : ∃ r : Fin pr.K × Fin pr.K × ((Fin n → W) × (Fin pr.rounds → Fin pr.M)) → ℝ,
      r = fun q => pr.law (degrade P κ) ((q.1, q.2.1), q.2.2) := ⟨_, rfl⟩
  have hr : ∀ q, 0 ≤ r q := fun q => by rw [hrdef]; exact law_nonneg pr _ hQ hA0 hB0 _
  have hrind : CondIndep r := by
    intro a b e
    simp only [hrdef, hUV]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hc := core hK r hr hrind
  -- the key law
  have h1 : (fun a => ∑ b, ∑ e, r (a, b, e)) = pr.keyLawA P := by
    funext a
    unfold KeyProtocol.keyLawA
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [hrdef]
    have := marg_lemma (T := Fin pr.rounds → Fin pr.M) κ hκ
      (fun zs t => pr.law P ((a, b), (zs, t)))
    try simp only at this
    rw [← this]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    exact law_degrade pr P κ a b e.1 e.2
  -- the leakage
  set Kc : (Fin n → Z) × (Fin pr.rounds → Fin pr.M) → (Fin n → W) × (Fin pr.rounds → Fin pr.M) → ℝ :=
    fun ez ew => (∏ i, κ (ez.1 i) (ew.1 i)) * (if ez.2 = ew.2 then 1 else 0) with hKc
  have hKch : IsChannel Kc := by
    intro ez
    refine ⟨fun ew => mul_nonneg (Finset.prod_nonneg (fun i _ => (hκ _).1 _)) (by split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [hKc]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ez.2]
    · simp only [if_true, mul_one]
      exact sum_prod_channel κ hκ ez.1
    · intro t _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (fun q : Fin pr.K × ((Fin n → W) × (Fin pr.rounds → Fin pr.M)) => ∑ b, r (q.1, b, q.2)) =
      pushChannel (fun q : Fin pr.K × ((Fin n → Z) × (Fin pr.rounds → Fin pr.M)) =>
        ∑ kb, pr.law P ((q.1, kb), q.2)) Kc := by
    funext q
    obtain ⟨a, ws, t⟩ := q
    simp only [hrdef, pushChannel, hKc, law_degrade]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun zs _ => ?_)
    rw [Finset.sum_eq_single t]
    · simp only [if_true, mul_one]
      rw [Finset.sum_mul]
    · intro t _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdpi := dpi (fun q : Fin pr.K × ((Fin n → Z) × (Fin pr.rounds → Fin pr.M)) =>
        ∑ kb, pr.law P ((q.1, kb), q.2))
    (fun q => Finset.sum_nonneg (fun kb _ => law_nonneg pr P hP.1 hA0 hB0 _)) Kc hKch
  -- the total mass
  have h3 : ∑ q, r q = ∑ w, pr.law P w := by
    simp only [hrdef]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have := marg_lemma (T := Fin pr.rounds → Fin pr.M) κ hκ
      (fun zs t => pr.law P ((a, b), (zs, t)))
    try simp only at this
    rw [← this]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    exact law_degrade pr P κ a b e.1 e.2
  have htot := total_le_one pr P hP ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, hK⟩
  -- the error probability
  have h4 : (∑ q, if q.1 ≠ q.2.1 then r q else 0) = pr.errorProb P := by
    unfold KeyProtocol.errorProb
    simp only [hrdef]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ne_eq, not_false_eq_true, if_true]
      have := marg_lemma (T := Fin pr.rounds → Fin pr.M) κ hκ
        (fun zs t => pr.law P ((a, b), (zs, t)))
      try simp only at this
      rw [← this]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      exact law_degrade pr P κ a b e.1 e.2
  have hlogK : 0 ≤ Real.logb 2 pr.K := Real.logb_nonneg (by norm_num) (by exact_mod_cast hK)
  rw [h1, h2, h3, h4] at hc
  unfold KeyProtocol.leakage
  linarith

open Filter Topology in
lemma keyRate_le_zero {Z W : Type*} [Fintype Z] [Fintype W] (P : X × Y × Z → ℝ) (hP : IsLaw P)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) (hind : CondIndep (degrade P κ))
    (pr : (n : ℕ) → KeyProtocol X Y n) (hseq : IsSecretKeySeq P pr) : keyRate pr ≤ 0 := by
  obtain ⟨hvalid, herr, hent, hleak⟩ := hseq
  have h1 : ∀ᶠ n in atTop, (pr n).errorProb P < 1 / 2 :=
    herr.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ n in atTop, Real.logb 2 ((pr n).K : ℝ) - entropy ((pr n).keyLawA P) < 1 :=
    hent.eventually (gt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ n in atTop, (pr n).leakage P < 1 :=
    hleak.eventually (gt_mem_nhds (by norm_num))
  have hbound : ∀ᶠ n in atTop, Real.logb 2 ((pr n).K : ℝ) ≤ 6 := by
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    have hb := protocol_bound (pr n) P hP κ hκ hind (hvalid n)
    have hK := (hvalid n).2.2
    have hlogK : 0 ≤ Real.logb 2 ((pr n).K : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hK)
    have := mul_le_mul_of_nonneg_right hn1.le hlogK
    linarith
  unfold keyRate
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨η, hη0, hηc⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hη : (0 : ℝ) < η := by exact_mod_cast hη0
  refine le_trans ?_ hηc.le
  apply Filter.liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hbound
  rw [Filter.eventually_atTop]
  refine ⟨max N0 (⌈6 / η⌉₊ + 1), fun n hn => ?_⟩
  have hnN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn6 : ⌈6 / η⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 _) hn6)
    linarith
  have hn6' : 6 / η < n := by
    have h1 : 6 / η ≤ ⌈6 / η⌉₊ := Nat.le_ceil _
    have h2 : ((⌈6 / η⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn6
    linarith
  have hle : Real.logb 2 ((pr n).K : ℝ) / n ≤ η := by
    rw [div_le_iff₀ hnpos]
    have := hN0 n hnN
    have h6 : 6 ≤ η * n := by
      rw [div_lt_iff₀ hη] at hn6'
      linarith
    linarith
  exact_mod_cast hle

/-- The trivial one-key protocol. -/
abbrev trivProt (n : ℕ) : KeyProtocol X Y n where
  a := 1
  b := 1
  rounds := 0
  M := 1
  K := 1
  pA := fun _ => 1
  pB := fun _ => 1
  msgA := fun _ _ _ _ => 0
  msgB := fun _ _ _ _ => 0
  keyA := fun _ _ _ => 0
  keyB := fun _ _ _ => 0

lemma triv_law {Z : Type*} [Fintype Z] {n : ℕ} (P : X × Y × Z → ℝ)
    (w : (Fin (trivProt (X := X) (Y := Y) n).K × Fin (trivProt (X := X) (Y := Y) n).K) ×
      ((Fin n → Z) × (Fin (trivProt (X := X) (Y := Y) n).rounds → Fin (trivProt (X := X) (Y := Y) n).M))) :
    (trivProt (X := X) (Y := Y) n).law P w =
      ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∏ i, P (xs i, ys i, w.2.1 i) := by
  unfold KeyProtocol.law
  refine Finset.sum_congr rfl (fun xs _ => Finset.sum_congr rfl (fun ys _ => ?_))
  have hcond : ∀ (ra : Fin (trivProt (X := X) (Y := Y) n).a) (rb : Fin (trivProt (X := X) (Y := Y) n).b),
      ((trivProt (X := X) (Y := Y) n).Produces xs ys ra rb w.2.2 ∧
        (trivProt (X := X) (Y := Y) n).keyA xs ra w.2.2 = w.1.1 ∧
        (trivProt (X := X) (Y := Y) n).keyB ys rb w.2.2 = w.1.2) := by
    intro ra rb
    refine ⟨fun i => i.elim0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [Fintype.sum_unique, Fintype.sum_unique, if_pos (hcond _ _)]
  simp

lemma triv_total {Z : Type*} [Fintype Z] {n : ℕ} (P : X × Y × Z → ℝ) (hP : IsLaw P) :
    ∑ e, ∑ kb, (trivProt (X := X) (Y := Y) n).law P ((0, kb), e) = 1 := by
  simp only [triv_law]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [← sum_prod_law (n := n) P hP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun xs _ => ?_)
  rw [Finset.sum_comm]

lemma triv_seq {Z : Type*} [Fintype Z] (P : X × Y × Z → ℝ) (hP : IsLaw P) :
    IsSecretKeySeq P (fun n => trivProt (X := X) (Y := Y) n) := by
  have hkey : ∀ n, (trivProt (X := X) (Y := Y) n).keyLawA P = fun _ => 1 := by
    intro n
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    unfold KeyProtocol.keyLawA
    rw [Finset.sum_comm]
    exact triv_total P hP
  have hent : ∀ n, entropy ((trivProt (X := X) (Y := Y) n).keyLawA P) = 0 := by
    intro n
    rw [hkey n]
    unfold entropy
    simp
  refine ⟨fun n => ⟨⟨fun _ => zero_le_one, by simp [trivProt]⟩, ⟨fun _ => zero_le_one, by simp [trivProt]⟩,
    Nat.one_pos⟩, ?_, ?_, ?_⟩
  · have : ∀ n, (trivProt (X := X) (Y := Y) n).errorProb P = 0 := by
      intro n
      unfold KeyProtocol.errorProb
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg (not_not.mpr (Subsingleton.elim _ _))]
    simp only [this]
    exact tendsto_const_nhds
  · have : ∀ n, Real.logb 2 ((trivProt (X := X) (Y := Y) n).K : ℝ) -
        entropy ((trivProt (X := X) (Y := Y) n).keyLawA P) = 0 := by
      intro n
      rw [hent n]
      simp [trivProt]
    simp only [this]
    exact tendsto_const_nhds
  · have : ∀ n, (trivProt (X := X) (Y := Y) n).leakage P = 0 := by
      intro n
      unfold KeyProtocol.leakage mutualInfo
      have e1 : entropy (fun q : Fin (trivProt (X := X) (Y := Y) n).K × _ =>
          ∑ kb, (trivProt (X := X) (Y := Y) n).law P ((q.1, kb), q.2)) =
          entropy (fun b => ∑ a, ∑ kb, (trivProt (X := X) (Y := Y) n).law P ((a, kb), b)) := by
        unfold entropy
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_unique]
      have e2 : (fun a : Fin (trivProt (X := X) (Y := Y) n).K =>
          ∑ b, ∑ kb, (trivProt (X := X) (Y := Y) n).law P ((a, kb), b)) = fun _ => 1 := by
        funext a
        have ha : a = 0 := Subsingleton.elim _ _
        subst ha
        exact triv_total P hP
      rw [e1, e2]
      unfold entropy
      simp
    simp only [this]
    exact tendsto_const_nhds

lemma keyRate_triv : keyRate (fun n => trivProt (X := X) (Y := Y) n) = 0 := by
  unfold keyRate
  simp [trivProt]

theorem skr_zero {Z W : Type*} [Fintype Z] [Fintype W] (P : X × Y × Z → ℝ) (hP : IsLaw P)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) (hind : CondIndep (degrade P κ)) :
    secretKeyRate P = 0 := by
  apply le_antisymm
  · exact iSup₂_le (fun pr hpr => keyRate_le_zero P hP κ hκ hind pr hpr)
  · have := le_iSup₂ (f := fun (pr : (n : ℕ) → KeyProtocol X Y n) (_ : IsSecretKeySeq P pr) =>
      keyRate pr) (fun n => trivProt n) (triv_seq P hP)
    rw [keyRate_triv] at this
    exact this

end A4SK


namespace A4FC

open A4SK

lemma sum_fun_prod {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (g : A → B → ℝ)
    (hg : ∀ a, ∑ b, g a b = 1) (a0 : A) (b0 : B) :
    ∑ f : A → B, (∏ a, g a (f a)) * (if f a0 = b0 then 1 else 0) = g a0 b0 := by
  set h : A → B → ℝ := fun a b => if a = a0 then (if b = b0 then g a b else 0) else g a b with hh
  have e1 : ∀ f : A → B, (∏ a, g a (f a)) * (if f a0 = b0 then 1 else 0) = ∏ a, h a (f a) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun a => g a (f a)) (Finset.mem_univ a0),
      ← Finset.mul_prod_erase Finset.univ (fun a => h a (f a)) (Finset.mem_univ a0)]
    have e2 : ∏ a ∈ Finset.univ.erase a0, h a (f a) = ∏ a ∈ Finset.univ.erase a0, g a (f a) := by
      refine Finset.prod_congr rfl (fun a ha => ?_)
      simp only [hh, if_neg (Finset.ne_of_mem_erase ha)]
    rw [e2]
    simp only [hh, if_pos rfl]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun f _ => e1 f), ← Fintype.prod_sum,
    ← Finset.mul_prod_erase Finset.univ (fun a => ∑ b, h a b) (Finset.mem_univ a0)]
  have e3 : ∏ a ∈ Finset.univ.erase a0, ∑ b, h a b = 1 := by
    apply Finset.prod_eq_one
    intro a ha
    simp only [hh, if_neg (Finset.ne_of_mem_erase ha)]
    exact hg a
  rw [e3, mul_one]
  simp only [hh, if_pos rfl]
  rw [Finset.sum_ite_eq']
  simp

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

/-- The simulation protocol: Alice samples Eve's block and her own block and announces Eve's
block; Bob answers with a random response function. -/
noncomputable abbrev simProt (N a b M : ℕ) (eA : (Fin N → V) × (Fin N → X) ≃ Fin a)
    (eB : ((Fin N → V) → (Fin N → Y)) ≃ Fin b) (eM : (Fin N → V) ≃ Fin M)
    (pAf : (Fin N → V) × (Fin N → X) → ℝ) (pBf : ((Fin N → V) → (Fin N → Y)) → ℝ)
    (sv0 : Fin N → V) : FormationProtocol X Y N where
  s := 0
  a := a
  b := b
  rounds := 1
  M := M
  pA := fun i => pAf (eA.symm i)
  pB := fun j => pBf (eB.symm j)
  msgA := fun _ _ ra _ => eM (eA.symm ra).1
  msgB := fun _ _ _ _ => eM sv0
  outA := fun _ ra _ => (eA.symm ra).2
  outB := fun _ rb t => (eB.symm rb) (eM.symm (t 0))

lemma simProt_law (N a b M : ℕ) (eA : (Fin N → V) × (Fin N → X) ≃ Fin a)
    (eB : ((Fin N → V) → (Fin N → Y)) ≃ Fin b) (eM : (Fin N → V) ≃ Fin M)
    (pAf : (Fin N → V) × (Fin N → X) → ℝ) (pBf : ((Fin N → V) → (Fin N → Y)) → ℝ)
    (sv0 : Fin N → V) (w) :
    (simProt N a b M eA eB eM pAf pBf sv0).law w =
      pAf (eM.symm (w.2 0), w.1.1) *
        ∑ f : (Fin N → V) → (Fin N → Y), pBf f *
          (if f (eM.symm (w.2 0)) = w.1.2 then 1 else 0) := by
  unfold FormationProtocol.law
  haveI : Unique (Fin (2 ^ (simProt N a b M eA eB eM pAf pBf sv0).s)) :=
    ⟨⟨⟨0, by simp⟩⟩, fun k => Fin.ext (by
      have h2 : (2 : ℕ) ^ (simProt N a b M eA eB eM pAf pBf sv0).s = 1 := rfl
      have := lt_of_lt_of_eq k.2 h2
      show (k : ℕ) = 0
      omega)⟩
  rw [Fintype.sum_unique]
  simp only [pow_zero, div_one, one_mul]
  have hP : ∀ (ra : Fin a) (rb : Fin b),
      (simProt N a b M eA eB eM pAf pBf sv0).Produces default ra rb w.2 ↔
        w.2 0 = eM (eA.symm ra).1 := by
    intro ra rb
    unfold FormationProtocol.Produces
    constructor
    · intro h
      have := h 0
      simpa using this
    · intro h i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa using h
  have step1 : ∀ (ra : Fin a) (rb : Fin b),
      pAf (eA.symm ra) * pBf (eB.symm rb) *
        (if (simProt N a b M eA eB eM pAf pBf sv0).Produces default ra rb w.2 ∧
          (eA.symm ra).2 = w.1.1 ∧ (eB.symm rb) (eM.symm (w.2 0)) = w.1.2 then 1 else 0) =
      pAf (eA.symm ra) * pBf (eB.symm rb) *
        (if w.2 0 = eM (eA.symm ra).1 ∧ (eA.symm ra).2 = w.1.1 ∧
          (eB.symm rb) (eM.symm (w.2 0)) = w.1.2 then 1 else 0) := by
    intro ra rb
    rw [if_congr (and_congr (hP ra rb) Iff.rfl) rfl rfl]
  show (∑ ra : Fin a, ∑ rb : Fin b, pAf (eA.symm ra) * pBf (eB.symm rb) *
        (if (simProt N a b M eA eB eM pAf pBf sv0).Produces default ra rb w.2 ∧
          (eA.symm ra).2 = w.1.1 ∧ (eB.symm rb) (eM.symm (w.2 0)) = w.1.2 then 1 else 0)) = _
  rw [Finset.sum_congr rfl (fun ra _ => Finset.sum_congr rfl (fun rb _ => step1 ra rb))]
  rw [Equiv.sum_comp eA.symm (fun p => ∑ rb : Fin b,
    pAf p * pBf (eB.symm rb) *
      (if w.2 0 = eM p.1 ∧ p.2 = w.1.1 ∧ (eB.symm rb) (eM.symm (w.2 0)) = w.1.2 then 1 else 0))]
  rw [Finset.sum_congr rfl (fun p _ => Equiv.sum_comp eB.symm (fun f => pAf p * pBf f *
      (if w.2 0 = eM p.1 ∧ p.2 = w.1.1 ∧ f (eM.symm (w.2 0)) = w.1.2 then (1 : ℝ) else 0)))]
  rw [Finset.sum_eq_single (eM.symm (w.2 0), w.1.1)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    simp only [Equiv.apply_symm_apply, true_and]
    ring
  · intro p _ hp
    apply Finset.sum_eq_zero
    intro f _
    rw [if_neg]
    · ring
    · rintro ⟨h1, h2, _⟩
      apply hp
      have : p.1 = eM.symm (w.2 0) := by rw [h1, Equiv.symm_apply_apply]
      exact Prod.ext this h2
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fc_zero {Z : Type*} [Fintype Z] (P : X × Y × Z → ℝ) (hP : IsLaw P) (κ : Z → V → ℝ)
    (hκ : IsChannel κ) (hind : CondIndep (degrade P κ)) : formationCost P = 0 := by
  set Q := degrade P κ with hQdef
  have hQ : ∀ q, 0 ≤ Q q :=
    fun q => Finset.sum_nonneg (fun z _ => mul_nonneg (hP.1 _) ((hκ z).1 _))
  -- nonemptiness
  have hne : Nonempty (X × Y × Z) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ q : X × Y × Z, P q = 0 := Finset.sum_of_isEmpty _
    linarith [hP.2]
  obtain ⟨⟨x0, y0, z0⟩⟩ := hne
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ v : V, κ z0 v = 0 := Finset.sum_of_isEmpty _
    linarith [(hκ z0).2]
  obtain ⟨v0⟩ := hV
  have hYpos : (0 : ℝ) < Fintype.card Y := by
    have : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y0⟩
    exact_mod_cast this
  set QXV : X → V → ℝ := fun x v => ∑ y, Q (x, y, v) with hQXV
  set QV : V → ℝ := fun v => ∑ x, ∑ y, Q (x, y, v) with hQV
  set c : V → Y → ℝ := fun v y => if QV v = 0 then 1 / Fintype.card Y else (∑ x, Q (x, y, v)) / QV v
    with hcdef
  have hc0 : ∀ v y, 0 ≤ c v y := by
    intro v y
    simp only [hcdef]
    split_ifs
    · positivity
    · exact div_nonneg (Finset.sum_nonneg (fun _ _ => hQ _))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hQ _)))
  have hc1 : ∀ v, ∑ y, c v y = 1 := by
    intro v
    simp only [hcdef]
    split_ifs with hv
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    · rw [← Finset.sum_div, Finset.sum_comm]
      exact div_self hv
  have hfact : ∀ x y v, Q (x, y, v) = QXV x v * c v y := by
    intro x y v
    simp only [hQXV, hcdef]
    by_cases hv : QV v = 0
    · rw [if_pos hv]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => hQ (a, b, v)))).mp hv x (Finset.mem_univ x)
      rw [h1, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hQ (x, b, v))).mp h1 y (Finset.mem_univ y)
    · rw [if_neg hv]
      have h : Q (x, y, v) * QV v = QXV x v * ∑ x, Q (x, y, v) := hind x y v
      rw [← mul_div_assoc, eq_div_iff hv]
      exact h
  have hQ1 : ∑ v, QV v = 1 := by
    simp only [hQV, hQdef, degrade]
    rw [← hP.2, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.mul_sum, (hκ z).2, mul_one]
  have hQXV_sum : ∀ v, ∑ x, QXV x v = QV v := fun v => rfl
  apply le_antisymm
  · -- the zero rate is achievable
    have hrate : IsFormationRate P 0 := by
      refine ⟨le_refl 0, fun ε hε => ⟨0, fun N _ => ?_⟩⟩
      obtain ⟨a, ⟨eA⟩⟩ : ∃ a : ℕ, Nonempty ((Fin N → V) × (Fin N → X) ≃ Fin a) :=
        ⟨_, ⟨Fintype.equivFin _⟩⟩
      obtain ⟨b, ⟨eB⟩⟩ : ∃ b : ℕ, Nonempty (((Fin N → V) → (Fin N → Y)) ≃ Fin b) :=
        ⟨_, ⟨Fintype.equivFin _⟩⟩
      obtain ⟨M, ⟨eM⟩⟩ : ∃ M : ℕ, Nonempty ((Fin N → V) ≃ Fin M) :=
        ⟨_, ⟨Fintype.equivFin _⟩⟩
      set pAf : (Fin N → V) × (Fin N → X) → ℝ := fun p => ∏ k, QXV (p.2 k) (p.1 k) with hpAf
      set pBf : ((Fin N → V) → (Fin N → Y)) → ℝ :=
        fun f => ∏ vs : Fin N → V, ∏ k, c (vs k) (f vs k) with hpBf
      have hg : ∀ vs : Fin N → V, ∑ ys : Fin N → Y, ∏ k, c (vs k) (ys k) = 1 := by
        intro vs
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one (fun k _ => hc1 _)
      refine ⟨simProt N a b M eA eB eM pAf pBf (fun _ => v0), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_,
        fun zs t => ∏ k, κ (zs k) ((eM.symm (t 0)) k), ?_, ?_⟩
      · intro i
        show 0 ≤ pAf (eA.symm i)
        simp only [hpAf]
        exact Finset.prod_nonneg (fun k _ => Finset.sum_nonneg (fun _ _ => hQ _))
      · show ∑ i, pAf (eA.symm i) = 1
        rw [Equiv.sum_comp eA.symm pAf, Fintype.sum_prod_type]
        simp only [hpAf]
        have : ∀ vs : Fin N → V, ∑ xs : Fin N → X, ∏ k, QXV (xs k) (vs k) = ∏ k, QV (vs k) := by
          intro vs
          rw [← Fintype.prod_sum (fun k x => QXV x (vs k))]
        simp only [this]
        rw [← Fintype.prod_sum (fun _ v => QV v)]
        exact Finset.prod_eq_one (fun k _ => hQ1)
      · intro j
        show 0 ≤ pBf (eB.symm j)
        simp only [hpBf]
        exact Finset.prod_nonneg (fun vs _ => Finset.prod_nonneg (fun k _ => hc0 _ _))
      · show ∑ j, pBf (eB.symm j) = 1
        rw [Equiv.sum_comp eB.symm pBf]
        simp only [hpBf]
        rw [← Fintype.prod_sum (fun (vs : Fin N → V) (ys : Fin N → Y) => ∏ k, c (vs k) (ys k))]
        exact Finset.prod_eq_one (fun vs _ => hg vs)
      · simp
      · intro zs
        refine ⟨fun t => Finset.prod_nonneg (fun k _ => (hκ _).1 _), ?_⟩
        show ∑ t : Fin 1 → Fin M, ∏ k, κ (zs k) ((eM.symm (t 0)) k) = 1
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin M))
          (fun t : Fin 1 → Fin M => ∏ k, κ (zs k) ((eM.symm (t 0)) k))
          (fun m => ∏ k, κ (zs k) ((eM.symm m) k)) (fun t => rfl)]
        rw [Fintype.sum_equiv eM.symm (fun m => ∏ k, κ (zs k) ((eM.symm m) k))
          (fun vs => ∏ k, κ (zs k) (vs k)) (fun m => rfl)]
        exact sum_prod_channel κ hκ zs
      · have heq : ∀ w, (simProt N a b M eA eB eM pAf pBf (fun _ => v0)).law w =
            (simProt N a b M eA eB eM pAf pBf (fun _ => v0)).targetLaw P
              (fun zs t => ∏ k, κ (zs k) ((eM.symm (t 0)) k)) w := by
          intro w
          rw [simProt_law N a b M eA eB eM pAf pBf (fun _ => v0) w]
          have h1 : (∑ f : (Fin N → V) → (Fin N → Y), (∏ vs, ∏ k, c (vs k) (f vs k)) *
              (if f (eM.symm (w.2 0)) = w.1.2 then (1 : ℝ) else 0)) =
              ∏ k, c ((eM.symm (w.2 0)) k) (w.1.2 k) := by
            convert sum_fun_prod (fun (vs : Fin N → V) (ys : Fin N → Y) => ∏ k, c (vs k) (ys k))
              hg (eM.symm (w.2 0)) w.1.2 using 1
            exact Finset.sum_congr rfl (fun f _ => by congr)
          simp only [hpBf]
          rw [h1]
          unfold FormationProtocol.targetLaw
          have h2 : ∑ zs : Fin N → Z, (∏ i, P (w.1.1 i, w.1.2 i, zs i)) *
              ∏ k, κ (zs k) ((eM.symm (w.2 0)) k) =
              ∏ k, Q (w.1.1 k, w.1.2 k, (eM.symm (w.2 0)) k) := by
            simp only [hQdef, degrade]
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl (fun zs _ => ?_)
            rw [Finset.prod_mul_distrib]
          rw [h2]
          simp only [hpAf]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun k _ => ?_)
          rw [hfact]
        have hfun := funext heq
        unfold tvDist
        rw [hfun]
        simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
        exact hε.le
    unfold formationCost
    exact iInf₂_le (f := fun (R : ℝ) (_ : IsFormationRate P R) => (R : EReal)) 0 hrate
  · unfold formationCost
    exact le_iInf₂ (fun R hR => by exact_mod_cast hR.1)

end A4FC


open A4F1 A4F1b A4SK A4FC in
/-- Eq. (I.4), arXiv:2607.25838v2, p. 15. -/
theorem solution (α : ℝ) (h₂ : 2 ≤ α) (h₃ : α ≤ 3) :
    IsChannel (starDegradation α) ∧
    (∀ x y : ZMod 3, degrade (horSource α) (starDegradation α) (x, y, none) = 2 / 21) ∧
    CondIndep (degrade (horSource α) (starDegradation α)) ∧
    formationCost (horSource α) = 0 ∧ intrinsicInfo (horSource α) = 0 ∧
    secretKeyRate (horSource α) = 0 := by
  have hw2 : ∀ d, 2 ≤ horWeight α d := by
    intro d
    unfold horWeight
    split_ifs <;> linarith
  have hwpos : ∀ d, 0 < horWeight α d := fun d => by linarith [hw2 d]
  -- the channel
  have hchan : IsChannel (starDegradation α) := by
    intro z
    rcases z with _ | c
    · refine ⟨fun o => ?_, ?_⟩
      · rcases o with _ | c' <;> simp [starDegradation]
      · rw [Fintype.sum_option]
        simp [starDegradation]
    · have h1 : 2 / horWeight α (c.2 - c.1) ≤ 1 := by
        rw [div_le_one (hwpos _)]; exact hw2 _
      have h0 : 0 ≤ 2 / horWeight α (c.2 - c.1) := div_nonneg (by norm_num) (hwpos _).le
      refine ⟨fun o => ?_, ?_⟩
      · rcases o with _ | c'
        · exact h0
        · show 0 ≤ (if c' = c then 1 - 2 / horWeight α (c.2 - c.1) else 0)
          split_ifs <;> linarith
      · rw [Fintype.sum_option]
        show 2 / horWeight α (c.2 - c.1) +
          ∑ c' : ZMod 3 × ZMod 3, (if c' = c then 1 - 2 / horWeight α (c.2 - c.1) else 0) = 1
        rw [Finset.sum_ite_eq']
        simp
  -- entries of the degraded source
  have hdeg_none : ∀ x y : ZMod 3, degrade (horSource α) (starDegradation α) (x, y, none) = 2 / 21 := by
    intro x y
    unfold degrade
    rw [Fintype.sum_option]
    show (if x = y then (2 : ℝ) / 21 else 0) * 1 +
      ∑ c : ZMod 3 × ZMod 3, (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0) *
        (2 / horWeight α (c.2 - c.1)) = 2 / 21
    by_cases hxy : x = y
    · rw [if_pos hxy]
      have : ∀ c : ZMod 3 × ZMod 3, (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0) *
          (2 / horWeight α (c.2 - c.1)) = 0 := by
        intro c; rw [if_neg (fun h => h.2 hxy), zero_mul]
      rw [Finset.sum_congr rfl (fun c _ => this c)]
      simp
    · rw [if_neg hxy, zero_mul, zero_add]
      rw [Finset.sum_eq_single (x, y)]
      · rw [if_pos ⟨rfl, hxy⟩]
        have := hwpos (y - x)
        field_simp
      · intro c _ hc
        rw [if_neg (fun h => hc h.1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hdeg_some : ∀ (x y : ZMod 3) (c' : ZMod 3 × ZMod 3),
      degrade (horSource α) (starDegradation α) (x, y, some c') =
        if (x, y) = c' then (if c'.1 ≠ c'.2 then horWeight α (c'.2 - c'.1) / 21 *
          (1 - 2 / horWeight α (c'.2 - c'.1)) else 0) else 0 := by
    intro x y c'
    unfold degrade
    rw [Fintype.sum_option]
    show (if x = y then (2 : ℝ) / 21 else 0) * 0 +
      ∑ c : ZMod 3 × ZMod 3, (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0) *
        (if c' = c then 1 - 2 / horWeight α (c.2 - c.1) else 0) = _
    rw [mul_zero, zero_add]
    rw [Finset.sum_eq_single c']
    · rw [if_pos rfl]
      by_cases h : (x, y) = c'
      · subst h
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy]
      · rw [if_neg (fun h' => h h'.1.symm), if_neg h, zero_mul]
    · intro c _ hc
      rw [if_neg (Ne.symm hc), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP0 : ∀ q, 0 ≤ horSource α q := by
    rintro ⟨x, y, z⟩
    rcases z with _ | c
    · show 0 ≤ (if x = y then (2 : ℝ) / 21 else 0)
      split_ifs <;> norm_num
    · show 0 ≤ (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0)
      split_ifs
      · exact div_nonneg (hwpos _).le (by norm_num)
      · exact le_refl 0
  -- conditional independence
  have hci : CondIndep (degrade (horSource α) (starDegradation α)) := by
    intro x y o
    rcases o with _ | c'
    · simp only [hdeg_none]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · simp only [hdeg_some]
      set m := (if c'.1 ≠ c'.2 then horWeight α (c'.2 - c'.1) / 21 *
          (1 - 2 / horWeight α (c'.2 - c'.1)) else 0)
      have hrow : ∀ x : ZMod 3, ∑ b : ZMod 3, (if (x, b) = c' then m else 0) =
          if x = c'.1 then m else 0 := by
        intro x
        by_cases hx : x = c'.1
        · rw [if_pos hx, Finset.sum_eq_single c'.2]
          · rw [if_pos (by rw [hx])]
          · intro b _ hb
            rw [if_neg]
            intro h; apply hb; rw [← h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hx]
          exact Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h => hx (by rw [← h]))])
      have hcol : ∑ a : ZMod 3, (if (a, y) = c' then m else 0) = if y = c'.2 then m else 0 := by
        by_cases hy : y = c'.2
        · rw [if_pos hy, Finset.sum_eq_single c'.1]
          · rw [if_pos (by rw [hy])]
          · intro a _ ha
            rw [if_neg]
            intro h; apply ha; rw [← h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hy]
          exact Finset.sum_eq_zero (fun a _ => by rw [if_neg (fun h => hy (by rw [← h]))])
      have htot : ∑ a : ZMod 3, ∑ b : ZMod 3, (if (a, b) = c' then m else 0) = m := by
        simp only [hrow]
        rw [Finset.sum_ite_eq']
        simp
      rw [htot, hrow x, hcol]
      by_cases hx : x = c'.1 <;> by_cases hy : y = c'.2
      · rw [if_pos (Prod.ext hx hy), if_pos hx, if_pos hy]
      · rw [if_neg (fun h => hy (by rw [← h])), if_pos hx, if_neg hy]; ring
      · rw [if_neg (fun h => hx (by rw [← h])), if_neg hx]; ring
      · rw [if_neg (fun h => hx (by rw [← h])), if_neg hx]; ring
  -- the source is a law
  have hlaw : IsLaw (horSource α) := by
    refine ⟨hP0, ?_⟩
    have hz : ∀ x y : ZMod 3, ∑ z, horSource α (x, y, z) =
        if x = y then 2 / 21 else horWeight α (y - x) / 21 := by
      intro x y
      rw [Fintype.sum_option]
      show (if x = y then (2 : ℝ) / 21 else 0) +
        ∑ c : ZMod 3 × ZMod 3, (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0) = _
      by_cases hxy : x = y
      · rw [if_pos hxy, if_pos hxy]
        have : ∀ c : ZMod 3 × ZMod 3,
            (if c = (x, y) ∧ x ≠ y then horWeight α (y - x) / 21 else 0) = 0 :=
          fun c => if_neg (fun h => h.2 hxy)
        rw [Finset.sum_congr rfl (fun c _ => this c)]
        simp
      · rw [if_neg hxy, if_neg hxy, zero_add, Finset.sum_eq_single (x, y)]
        · rw [if_pos ⟨rfl, hxy⟩]
        · intro c _ hc
          rw [if_neg (fun h => hc h.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, hz]
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv]
    have m0 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
    have m1 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
    simp only [Finset.sum_insert m0, Finset.sum_insert m1, Finset.sum_singleton, horWeight]
    have d1 : (1 : ZMod 3) - 0 = 1 := by decide
    have d2 : (2 : ZMod 3) - 0 = 2 := by decide
    have d3 : (0 : ZMod 3) - 1 = 2 := by decide
    have d4 : (2 : ZMod 3) - 1 = 1 := by decide
    have d5 : (0 : ZMod 3) - 2 = 1 := by decide
    have d6 : (1 : ZMod 3) - 2 = 2 := by decide
    have n01 : (0 : ZMod 3) ≠ 1 := by decide
    have n02 : (0 : ZMod 3) ≠ 2 := by decide
    have n10 : (1 : ZMod 3) ≠ 0 := by decide
    have n12 : (1 : ZMod 3) ≠ 2 := by decide
    have n20 : (2 : ZMod 3) ≠ 0 := by decide
    have n21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [d1, d2, d3, d4, d5, d6, n01, n02, n10, n12, n20, n21, if_false, if_true,
      eq_self_iff_true, if_pos, sub_self]
    ring
  refine ⟨hchan, hdeg_none, hci, fc_zero _ hlaw _ hchan hci, ?_, skr_zero _ hlaw _ hchan hci⟩
  apply le_antisymm
  · have hcmi := cmi_zero_of_indep _ (fun q => Finset.sum_nonneg (fun z _ =>
      mul_nonneg (hP0 _) ((hchan z).1 _))) hci
    unfold intrinsicInfo
    set e := Fintype.equivFin (Option (ZMod 3 × ZMod 3))
    have hch' : IsChannel (fun z (j : Fin (Fintype.card (Option (ZMod 3 × ZMod 3)))) =>
        starDegradation α z (e.symm j)) := by
      intro z
      refine ⟨fun j => (hchan z).1 _, ?_⟩
      rw [Equiv.sum_comp e.symm (fun o => starDegradation α z o)]
      exact (hchan z).2
    have hci' : CondIndep (degrade (horSource α) (fun z (j : Fin (Fintype.card
        (Option (ZMod 3 × ZMod 3)))) => starDegradation α z (e.symm j))) :=
      fun a b j => hci a b (e.symm j)
    refine iInf_le_of_le (Fintype.card (Option (ZMod 3 × ZMod 3)))
      (iInf_le_of_le (fun z j => starDegradation α z (e.symm j)) (iInf_le_of_le hch' ?_))
    have h0 : condMutualInfo (degrade (horSource α) (fun z (j : Fin (Fintype.card
        (Option (ZMod 3 × ZMod 3)))) => starDegradation α z (e.symm j))) = 0 :=
      cmi_zero_of_indep _ (fun q => Finset.sum_nonneg (fun z _ =>
        mul_nonneg (hP0 _) ((hch' z).1 _))) hci'
    rw [h0]
    simp
  · exact f1_nonneg _ hP0
