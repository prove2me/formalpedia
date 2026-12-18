-- Prove2me | solution 1 for RandQLDPCGV.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:02:31.447391+00:00
-- url     : https://prove2.me/submissions/b626403f-ef5f-413f-9417-9faf73c37aff

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Theorems.hex_69.hex_92.Thm_RandQLDPCGV_lemma_4_1

open RandQLDPCGV
namespace L43

/-- The weight generating function of a product alphabet. -/
lemma sum_pow_wt {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) :
    ∑ e : QV p ι, lam ^ (wt e) = (1 + ((p : ℝ) ^ 2 - 1) * lam) ^ Fintype.card ι := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hwt : ∀ e : QV p ι, lam ^ (wt e) = ∏ i, (if e i ≠ 0 then lam else 1) := by
    intro e
    unfold wt
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hwt]
  rw [← Fintype.prod_sum (fun _ (a : ZMod p × ZMod p) => if a ≠ 0 then lam else 1)]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc : (Finset.univ.filter fun a : ZMod p × ZMod p => ¬ a ≠ 0) = {0} := by
    ext a
    simp
  rw [hc, Finset.card_singleton]
  have hc2 : (Finset.univ.filter fun a : ZMod p × ZMod p => a ≠ 0).card = p ^ 2 - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card]
    ring
  rw [hc2, nsmul_eq_mul, one_smul]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  push_cast [Nat.cast_sub hp1]
  ring

/-- The volume bound for Hamming balls over the alphabet `F_p²`. -/
lemma card_wt_le {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : ℕ) :
    ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤
      ((p : ℝ) ^ 2) ^ ((Fintype.card ι : ℝ) * Htilde (p ^ 2) ((hh : ℝ) / (Fintype.card ι : ℝ))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set N := Fintype.card ι with hN
  set q : ℝ := (p : ℝ) ^ 2 with hq
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq1 : (1 : ℝ) < q := by rw [hq]; nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  -- the total count
  have htot : ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ q ^ (N : ℝ) := by
    have h1 : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ Fintype.card (QV p ι) :=
      Finset.card_le_univ _
    have h2 : (Fintype.card (QV p ι) : ℝ) = q ^ (N : ℝ) := by
      rw [Real.rpow_natCast, hq, hN]
      simp [QV, Fintype.card_fun, Fintype.card_prod, ZMod.card]
      ring
    rw [← h2]
    exact_mod_cast h1
  unfold Htilde
  split_ifs with ht
  · -- the entropy branch
    set t : ℝ := (hh : ℝ) / N with htdef
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · -- no coordinates: the only vector is `0`
      have hcard : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ 1 := by
        have h1 : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ Fintype.card (QV p ι) :=
          Finset.card_le_univ _
        have h2 : Fintype.card (QV p ι) = 1 := by
          simp [QV, Fintype.card_fun, ← hN, hN0]
        omega
      have : (1 : ℝ) ≤ q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) := by
        rw [hN0]
        simp
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        _ ≤ _ := this
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    rcases Nat.eq_zero_or_pos hh with hh0 | hhpos
    · -- radius zero: only the zero vector
      have hcard : (Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh0, nonpos_iff_eq_zero] at ha hb
        have hza : a = 0 := by
          unfold wt at ha
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
          funext i
          simpa using ha (Finset.mem_univ i)
        have hzb : b = 0 := by
          unfold wt at hb
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
          funext i
          simpa using hb (Finset.mem_univ i)
        rw [hza, hzb]
      have ht0 : t = 0 := by rw [htdef, hh0]; simp
      have : (1 : ℝ) ≤ q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) := by
        rw [ht0]
        simp [BeatingGV42.Hq, Real.qaryEntropy]
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        _ ≤ _ := this
    -- `0 < t ≤ 1 − 1/q`
    have hhR : (0 : ℝ) < hh := by exact_mod_cast hhpos
    have ht0 : 0 < t := by rw [htdef]; positivity
    have ht' : t ≤ 1 - 1 / q := by
      have : ((p ^ 2 : ℕ) : ℝ) = q := by rw [hq]; push_cast; ring
      rw [this] at ht
      exact ht
    have ht1 : t < 1 := by
      have : 0 < 1 / q := by positivity
      linarith
    have h1t : 0 < 1 - t := by linarith
    set lam : ℝ := t / ((q - 1) * (1 - t)) with hlam
    have hlam0 : 0 < lam := by
      rw [hlam]
      apply div_pos ht0
      apply mul_pos (by linarith) h1t
    -- Markov-type bound
    have hgen := sum_pow_wt (p := p) (ι := ι) lam
    have hmark : ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) * lam ^ hh ≤
        (1 + (q - 1) * lam) ^ N := by
      have hlam1 : lam ≤ 1 := by
        rw [hlam, div_le_one (mul_pos (by linarith) h1t)]
        -- t ≤ (q - 1)(1 - t) ⟺ t q ≤ q - 1 ⟺ t ≤ 1 - 1/q
        have : t * q ≤ q - 1 := by
          have := mul_le_mul_of_nonneg_right ht' hq0.le
          rw [sub_mul, one_div, inv_mul_cancel₀ hq0.ne'] at this
          linarith
        nlinarith
      rw [← hgen]
      calc ((Finset.univ.filter fun e : QV p ι => wt e ≤ hh).card : ℝ) * lam ^ hh
          = ∑ _e ∈ Finset.univ.filter (fun e : QV p ι => wt e ≤ hh), lam ^ hh := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e : QV p ι => wt e ≤ hh), lam ^ (wt e) := by
            apply Finset.sum_le_sum
            intro e he
            rw [Finset.mem_filter] at he
            exact pow_le_pow_of_le_one hlam0.le hlam1 he.2
        _ ≤ ∑ e : QV p ι, lam ^ (wt e) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun e _ _ => pow_nonneg hlam0.le _)
    have h1lam : 1 + (q - 1) * lam = 1 / (1 - t) := by
      have hq1' : q - 1 ≠ 0 := by linarith
      have h1t' : 1 - t ≠ 0 := h1t.ne'
      rw [hlam]
      field_simp
      ring
    -- the entropy identity
    have hH : q ^ ((N : ℝ) * BeatingGV42.Hq (p ^ 2) t) = (1 / (1 - t)) ^ N / lam ^ hh := by
      have hqE : BeatingGV42.Hq (p ^ 2) t * Real.log q = Real.qaryEntropy (p ^ 2) t := by
        unfold BeatingGV42.Hq
        have : Real.log ((p ^ 2 : ℕ) : ℝ) = Real.log q := by rw [hq]; push_cast; ring_nf
        rw [this]
        field_simp
      rw [Real.rpow_def_of_pos hq0]
      have hhN : (hh : ℝ) = t * N := by rw [htdef]; field_simp
      have hcast : (((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
        have hp1' : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        push_cast [Nat.cast_sub hp1']
        ring
      have hqE2 : Real.qaryEntropy (p ^ 2) t =
          t * Real.log (q - 1) - t * Real.log t - (1 - t) * Real.log (1 - t) := by
        unfold Real.qaryEntropy Real.binEntropy
        have e1 : (((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := hcast
        have e2 : ((((p ^ 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = q - 1 := by
          rw [hq]
          push_cast
          ring
        rw [e2, Real.log_inv, Real.log_inv]
        ring
      have hlog : Real.log ((1 / (1 - t)) ^ N / lam ^ hh) =
          N * (t * Real.log (q - 1) - t * Real.log t - (1 - t) * Real.log (1 - t)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, one_div,
          Real.log_inv, hlam, Real.log_div ht0.ne' (by positivity),
          Real.log_mul (by linarith) h1t.ne', hhN]
        ring
      rw [← Real.exp_log (show 0 < (1 / (1 - t)) ^ N / lam ^ hh by positivity), hlog]
      congr 1
      rw [← hqE2, ← hqE]
      ring
    rw [hH, le_div_iff₀ (by positivity), ← h1lam]
    exact hmark
  · -- the trivial branch
    rw [mul_one]
    exact htot

end L43

namespace L43b

variable {p : ℕ}

lemma mem_innerSum {κ ν : Type*} [Fintype κ] [Fintype ν] (L : κ → Submodule (ZMod p) (QV p ν))
    (v : QV p (κ × ν)) : v ∈ innerSum L ↔ ∀ i, block v i ∈ L i := by
  simp only [innerSum, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma block_add {κ μ : Type*} (v w : QV p (κ × μ)) (i : κ) :
    block (v + w) i = block v i + block w i := rfl

lemma wt_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (v : QV p (κ × ν)) :
    wt v = ∑ i, wt (block v i) := by
  classical
  unfold wt
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  rfl

lemma cosetWt_le {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι)
    (a : M) : cosetWt wt M v ≤ wt (v + (a : QV p ι)) :=
  ciInf_le (OrderBot.bddBelow _) a

lemma cosetWt_mem {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    ∃ a : M, cosetWt wt M v = wt (v + (a : QV p ι)) := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty (fun a : M => wt (v + (a : QV p ι))))
  exact ⟨a, ha.symm⟩

lemma sum_cosetWt_le {n μ ν : Type*} [Fintype n] [Fintype μ] [Fintype ν]
    (L : n → Submodule (ZMod p) (QV p ν)) (φ : n → (QV p μ →ₗ[ZMod p] QV p ν))
    (y : QV p (n × μ)) :
    ∑ i, cosetWt wt (L i) (φ i (block y i)) ≤ cosetWt wt (innerSum L) (PhiMap φ y) := by
  obtain ⟨a0, ha0⟩ := cosetWt_mem (innerSum L) (PhiMap φ y)
  rw [ha0, wt_blocks]
  apply Finset.sum_le_sum
  intro i _
  rw [block_add, block_Phi]
  exact cosetWt_le (L i) _ ⟨block (a0 : QV p (n × ν)) i, (mem_innerSum L _).mp a0.2 i⟩

end L43b

/-- Lemma 4.3 (arXiv:2610.02648v1, p. 17): under Random Model 2, for `y ∈ L_out^{⊥sym} \ L_out` with
`wt_q(y) = w` and every integer `h ≥ 0`,
`Pr[‖Φ(y)‖_{L_inn} ≤ h] ≤ (p^{−(n_inn+m)}/(1 − p^{−2n_inn}))^w (p²)^{w n_inn H̃_{p²}(h/(w n_inn))}`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m ninn : ℕ} (hm : m ≤ ninn)
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsIsotropic Lout)
    (y : QV p (Fin n × Fin m)) (hy : y ∈ logicals Lout) (w : ℕ) (hw : wtBlk y = w) (h : ℕ) :
    unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
        (fun Ψ => cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h) ≤
      ((p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)))) ^ w *
        ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  haveI hfinS : Finite (Submodule (ZMod p) (QV p (Fin ninn))) :=
    Finite.of_injective (fun L : Submodule (ZMod p) (QV p (Fin ninn)) => (L : Set (QV p (Fin ninn))))
      SetLike.coe_injective
  haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Fintype.ofFinite _
  set IE : Finset (Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Finset.univ.filter fun x => IsInnerEncoding x.1 x.2 with hIE
  set S := blockSupp y with hSdef
  have hSw : S.card = w := hw
  have hyS : ∀ i ∈ S, block y i ≠ 0 := by
    intro i hi
    simpa [hSdef, blockSupp] using hi
  have hySc : ∀ i ∉ S, block y i = 0 := by
    intro i hi
    by_contra h
    apply hi
    simpa [hSdef, blockSupp] using h
  set r : ℝ := (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) with hr
  -- the per-coordinate event
  set Ei : Fin n → QV p (Fin ninn) → Finset (Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    fun i e => IE.filter fun x => e - x.2 (block y i) ∈ x.1 with hEi
  have hEi_le : ∀ i ∈ S, ∀ e : QV p (Fin ninn), ((Ei i e).card : ℝ) ≤ r * IE.card := by
    intro i hi e
    by_cases he : e = 0
    · have hemp : Ei i e = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        simp only [hEi, hIE, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        apply hyS i hi
        apply hx.1.2.2.2.2
        have := x.1.neg_mem hx.2
        rw [he] at this
        simpa using this
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ r := by
        rw [hr]
        apply div_nonneg (by positivity)
        have : (1 : ℝ) ≤ (p : ℝ) ^ (2 * ninn) := one_le_pow₀ hp1.le
        linarith
      positivity
    · have h41 := (lemma_4_1 hm (block y i) (hyS i hi) e he).1
      unfold unifProb at h41
      have hset1 : {x | x ∈ innerEncodings p (Fin m) (Fin ninn) ∧ e - x.2 (block y i) ∈ x.1}
          = ↑(Ei i e) := by
        ext x
        simp [innerEncodings, hEi, hIE]
      have hset2 : innerEncodings p (Fin m) (Fin ninn) = ↑IE := by
        ext x
        simp [innerEncodings, hIE]
      rw [hset1, hset2, Set.ncard_coe_finset, Set.ncard_coe_finset] at h41
      rcases Nat.eq_zero_or_pos IE.card with h0 | hpos
      · have : (Ei i e).card ≤ IE.card := Finset.card_filter_le _ _
        rw [h0] at this ⊢
        have h00 : (Ei i e).card = 0 := by omega
        rw [h00]
        simp
      · have hposR : (0 : ℝ) < IE.card := by exact_mod_cast hpos
        rw [div_eq_iff hposR.ne'] at h41
        rw [h41]
  -- the bad patterns
  set B : Finset (Fin n → QV p (Fin ninn)) :=
    Finset.univ.filter fun e => (∀ i ∉ S, e i = 0) ∧ ∑ i, wt (e i) ≤ h with hB
  set G : (Fin n → QV p (Fin ninn)) → Finset (Fin n → Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    fun e => Fintype.piFinset fun i => if i ∈ S then Ei i (e i) else IE with hG
  have hspace : model2Space p (Fin n) (Fin m) (Fin ninn) = ↑(Fintype.piFinset fun _ : Fin n => IE) := by
    ext Ψ
    simp [model2Space, Fintype.mem_piFinset, hIE]
  have hsub : {Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
      cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h} ⊆ ↑(B.biUnion G) := by
    rintro Ψ ⟨hΨ, hcw⟩
    simp only [model2Space, Set.mem_setOf_eq] at hΨ
    have hmin : ∀ i, ∃ a : (Ψ i).1, cosetWt wt (Ψ i).1 ((Ψ i).2 (block y i)) =
        wt ((Ψ i).2 (block y i) + (a : QV p (Fin ninn))) := fun i => L43b.cosetWt_mem _ _
    choose a ha using hmin
    let e : Fin n → QV p (Fin ninn) := fun i =>
      if i ∈ S then (Ψ i).2 (block y i) + (a i : QV p (Fin ninn)) else 0
    have hsum := L43b.sum_cosetWt_le (fun i => (Ψ i).1) (fun i => (Ψ i).2) y
    have hcw' : cosetWt wt (innerSum fun i => (Ψ i).1) (PhiMap (fun i => (Ψ i).2) y) ≤ h := hcw
    have heB : e ∈ B := by
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi => by simp [e, hi], ?_⟩
      calc ∑ i, wt (e i) = ∑ i, (if i ∈ S then cosetWt wt (Ψ i).1 ((Ψ i).2 (block y i)) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S
            · simp only [e, hi, if_true]
              rw [ha i]
            · simp only [e, hi, if_false]
              unfold wt
              simp
        _ ≤ ∑ i, cosetWt wt (Ψ i).1 ((Ψ i).2 (block y i)) := by
            apply Finset.sum_le_sum
            intro i _
            split_ifs <;> simp
        _ ≤ h := hsum.trans hcw'
    rw [Finset.coe_biUnion]
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    refine ⟨e, heB, ?_⟩
    rw [hG, Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      simp only [hEi, hIE, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hΨ i, ?_⟩
      simp only [e, hi, if_true]
      rw [add_sub_cancel_left]
      exact (a i).2
    · rw [if_neg hi]
      simp only [hIE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hΨ i
  -- size of each `G e`
  have hGcard : ∀ e, ((G e).card : ℝ) ≤ r ^ w * (IE.card : ℝ) ^ n := by
    intro e
    rw [hG, Fintype.card_piFinset]
    push_cast
    have hle : ∀ i, (((if i ∈ S then Ei i (e i) else IE).card : ℕ) : ℝ)
        ≤ (if i ∈ S then r else 1) * IE.card := by
      intro i
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos hi]
        exact hEi_le i hi (e i)
      · rw [if_neg hi, if_neg hi, one_mul]
    calc ∏ i, (((if i ∈ S then Ei i (e i) else IE).card : ℕ) : ℝ)
        ≤ ∏ i, ((if i ∈ S then r else 1) * IE.card) :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hle i)
      _ = r ^ w * (IE.card : ℝ) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2
          rw [← hSw]
          congr 1
          ext i
          simp
  -- size of `B`
  have hBcard : (B.card : ℝ) ≤ ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) *
      Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by
    let F : (Fin n → QV p (Fin ninn)) → QV p (S × Fin ninn) := fun e ij => e ij.1.1 ij.2
    have hcardι : Fintype.card (S × Fin ninn) = w * ninn := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hSw]
    have hle : B.card ≤ (Finset.univ.filter fun e' : QV p (S × Fin ninn) => wt e' ≤ h).card := by
      apply Finset.card_le_card_of_injOn F
      · intro e he
        simp only [hB, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at he ⊢
        have hwF : wt (F e) = ∑ i, wt (e i) := by
          have h1 : wt (F e) = ∑ i : S, wt (e i.1) := by
            have := L43b.wt_blocks (p := p) (F e)
            rw [this]
            rfl
          rw [h1, Finset.sum_coe_sort S (fun i => wt (e i))]
          apply Finset.sum_subset (Finset.subset_univ S)
          intro i _ hi
          rw [he.1 i hi]
          unfold wt
          simp
        rw [hwF]
        exact he.2
      · intro e he e' he' hee'
        simp only [hB, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at he he'
        funext i
        by_cases hi : i ∈ S
        · funext j
          have := congrFun hee' (⟨i, hi⟩, j)
          exact this
        · rw [he.1 i hi, he'.1 i hi]
    have hvol := L43.card_wt_le (p := p) (ι := S × Fin ninn) h
    rw [hcardι] at hvol
    calc (B.card : ℝ) ≤ ((Finset.univ.filter fun e' : QV p (S × Fin ninn) => wt e' ≤ h).card : ℝ) := by
          exact_mod_cast hle
      _ ≤ _ := by
          push_cast at hvol ⊢
          exact hvol
  -- assemble
  unfold unifProb
  have hr_eq : r = (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) := by
    rcases Nat.eq_zero_or_pos ninn with hn0 | hnpos
    · have hm0 : m = 0 := by omega
      subst hn0
      subst hm0
      simp [hr]
    · rw [hr]
      rw [Real.rpow_neg hp0.le, Real.rpow_neg hp0.le, Real.rpow_natCast, Real.rpow_natCast]
      have hpow : (p : ℝ) ^ (2 * ninn) = (p : ℝ) ^ (ninn - m) * (p : ℝ) ^ (ninn + m) := by
        rw [← pow_add]
        congr 1
        omega
      have hden : (p : ℝ) ^ (2 * ninn) - 1 ≠ 0 := by
        have : (1 : ℝ) < (p : ℝ) ^ (2 * ninn) := one_lt_pow₀ hp1 (by omega)
        linarith
      have h1 : 1 - ((p : ℝ) ^ (2 * ninn))⁻¹ ≠ 0 := by
        have h2 : (1 : ℝ) < (p : ℝ) ^ (2 * ninn) := one_lt_pow₀ hp1 (by omega)
        have h3 : ((p : ℝ) ^ (2 * ninn))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
        linarith
      have hpne2 : (p : ℝ) ^ (ninn + m) ≠ 0 := by positivity
      field_simp
      rw [hpow]
  rw [← hr_eq]
  have hr0 : 0 ≤ r := by
    rw [hr]
    apply div_nonneg (by positivity)
    have : (1 : ℝ) ≤ (p : ℝ) ^ (2 * ninn) := one_le_pow₀ hp1.le
    linarith
  have hRHS0 : 0 ≤ r ^ w * ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) *
      Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) := by positivity
  rw [show (model2Space p (Fin n) (Fin m) (Fin ninn)).ncard =
      (Fintype.piFinset fun _ : Fin n => IE).card by rw [hspace, Set.ncard_coe_finset]]
  have hEv : (({Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
      cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h}.ncard : ℕ) : ℝ) ≤
      B.card * (r ^ w * (IE.card : ℝ) ^ n) := by
    have h1 : {Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
        cosetWt wt (model2Inner Ψ) (model2Phi Ψ y) ≤ h}.ncard ≤ (B.biUnion G).card := by
      rw [← Set.ncard_coe_finset (B.biUnion G)]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have h2 : ((B.biUnion G).card : ℝ) ≤ ∑ e ∈ B, ((G e).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ e ∈ B, ((G e).card : ℝ) ≤ ∑ _e ∈ B, r ^ w * (IE.card : ℝ) ^ n :=
      Finset.sum_le_sum fun e _ => hGcard e
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    calc _ ≤ ((B.biUnion G).card : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2.trans h3
  have hSPcard : ((Fintype.piFinset fun _ : Fin n => IE).card : ℝ) = (IE.card : ℝ) ^ n := by
    rw [Fintype.card_piFinset]
    simp
  rw [hSPcard]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (IE.card : ℝ) ^ n by positivity) with h0 | hpos
  · rw [← h0, div_zero]
    exact hRHS0
  · rw [div_le_iff₀ hpos]
    have hpow0 : (0 : ℝ) ≤ r ^ w := pow_nonneg hr0 w
    calc _ ≤ B.card * (r ^ w * (IE.card : ℝ) ^ n) := hEv
      _ = (B.card : ℝ) * r ^ w * (IE.card : ℝ) ^ n := by ring
      _ ≤ (((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) *
            Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) * r ^ w) * (IE.card : ℝ) ^ n := by
          gcongr
      _ = r ^ w * ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) *
            Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))) * (IE.card : ℝ) ^ n := by ring
