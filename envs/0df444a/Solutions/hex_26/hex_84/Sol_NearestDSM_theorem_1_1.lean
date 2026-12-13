-- Prove2me | solution 1 for NearestDSM.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T02:10:19.316008+00:00
-- url     : https://prove2.me/submissions/1fb37b66-e520-4694-8123-1238b20aa204

import Mathlib
import Definitions.hex_65.hex_cd.Def_NearestDSM_Xmat
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
open Matrix NearestDSM

private lemma mem_ds_iff_Amat {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    X ∈ doublyStochastic ℝ (Fin (n + 1)) ↔ (∀ a b, 0 ≤ X a b) ∧ Amat n *ᵥ (fun p => X p.1 p.2) = 1 := by
  rw [mem_doublyStochastic_iff_sum]
  have hcol (j) : (Amat n *ᵥ fun p => X p.1 p.2) (.inl j) = ∑ a, X a j := by simp [mulVec, dotProduct, Amat, Fintype.sum_prod_type]
  have hrow (r) : (Amat n *ᵥ fun p => X p.1 p.2) (.inr r) = ∑ b, X (Fin.castSucc r) b := by simp [mulVec, dotProduct, Amat, Fintype.sum_prod_type]
  refine ⟨fun ⟨hnn, hr, hc⟩ => ⟨hnn, funext fun k => by rcases k with j | r; exact (hcol j).trans (hc j); exact (hrow r).trans (hr _)⟩, fun ⟨hnn, hA⟩ => ?_⟩
  have hc (j) : ∑ a, X a j = 1 := by simpa [hcol] using congrFun hA (.inl j)
  have hr' (r) : ∑ b, X (Fin.castSucc r) b = 1 := by simpa [hrow] using congrFun hA (.inr r)
  refine ⟨hnn, fun a => Fin.lastCases ?_ hr' a, hc⟩
  have htot : ∑ i : Fin (n + 1), ∑ b, X i b = n + 1 := (Finset.sum_comm (f := X)).trans (by simp [hc])
  rw [Fin.sum_univ_castSucc] at htot
  simp only [hr', Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at htot; linarith

private inductive DWalk {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) → Type
  | nil (u) : DWalk X u u
  | fwd {a b v} : DWalk X (.inr b) v → DWalk X (.inl a) v
  | bwd {a b v} : 0 < X a b → DWalk X (.inl a) v → DWalk X (.inr b) v

private def DWalk.append {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u v w} :
    DWalk X u v → DWalk X v w → DWalk X u w
  | .nil _, q => q | .fwd p, q => .fwd (p.append q) | .bwd h p, q => .bwd h (p.append q)

private def DWalk.Δ {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u v} :
    DWalk X u v → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | .nil _ => 0
  | .fwd (a := a) (b := b) p => fun i j => p.Δ i j + if i = a ∧ j = b then 1 else 0
  | .bwd (a := a) (b := b) _ p => fun i j => p.Δ i j - if i = a ∧ j = b then 1 else 0

private lemma DWalk.Δ_spec {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u v} (p : DWalk X u v) :
    (∀ {w} (q : DWalk X v w), (p.append q).Δ = p.Δ + q.Δ) ∧ (∀ a b, p.Δ a b < 0 → 0 < X a b) ∧
    (∀ i, ∑ j, p.Δ i j = (if u = .inl i then 1 else 0) - (if v = .inl i then 1 else 0)) ∧
    (∀ j, ∑ i, p.Δ i j = (if v = .inr j then 1 else 0) - (if u = .inr j then 1 else 0)) := by
  induction p with
  | nil => exact ⟨fun _ => by ext; simp [DWalk.append, DWalk.Δ], fun _ _ h => by simp [DWalk.Δ] at h, fun _ => by simp [DWalk.Δ], fun _ => by simp [DWalk.Δ]⟩
  | @fwd a b v q ih => exact ⟨fun r => by ext i j; rw [Matrix.add_apply]; simp only [DWalk.append, DWalk.Δ, ih.1 r, Matrix.add_apply]; ring,
      fun i j h => by simp only [DWalk.Δ] at h; split_ifs at h <;> exact ih.2.1 i j (by linarith),
      fun i => by simp only [DWalk.Δ, Finset.sum_add_distrib, ih.2.2.1 i]; rcases eq_or_ne i a with rfl | hi <;> [(simp; ring); simp [hi, hi.symm]],
      fun j => by simp only [DWalk.Δ, Finset.sum_add_distrib, ih.2.2.2 j]; rcases eq_or_ne j b with rfl | h <;> [simp; simp [h, h.symm]]⟩
  | @bwd a b v hX q ih => exact ⟨fun r => by ext i j; rw [Matrix.add_apply]; simp only [DWalk.append, DWalk.Δ, ih.1 r, Matrix.add_apply]; ring,
      fun i j h => if h0 : i = a ∧ j = b then h0.1 ▸ h0.2 ▸ hX else ih.2.1 i j (by simp only [DWalk.Δ, h0, ↓reduceIte, sub_zero] at h; exact h),
      fun i => by simp only [DWalk.Δ, Finset.sum_sub_distrib, ih.2.2.1 i]; rcases eq_or_ne i a with rfl | h <;> [simp; simp [h, h.symm]],
      fun j => by simp only [DWalk.Δ, Finset.sum_sub_distrib, ih.2.2.2 j]; rcases eq_or_ne j b with rfl | h <;> [simp; simp [h, h.symm]]⟩

private lemma sum_sq_sub_eq {n : ℕ} (X Z Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∑ a, ∑ b, (Z a b - Xh a b) ^ 2 - ∑ a, ∑ b, (X a b - Xh a b) ^ 2 =
      ∑ a, ∑ b, (Z a b - X a b) ^ 2 - 2 * ∑ a, ∑ b, (Xh a b - X a b) * (Z a b - X a b) := by
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open Classical in
theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (∃! X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, X ∈ doublyStochastic ℝ (Fin (n + 1)) ∧
      ∀ Z ∈ doublyStochastic ℝ (Fin (n + 1)),
        ∑ a, ∑ b, (X a b - Xh a b) ^ 2 ≤ ∑ a, ∑ b, (Z a b - Xh a b) ^ 2) ∧
    ∀ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (X ∈ doublyStochastic ℝ (Fin (n + 1)) ∧ ∀ Z ∈ doublyStochastic ℝ (Fin (n + 1)),
          ∑ a, ∑ b, (X a b - Xh a b) ^ 2 ≤ ∑ a, ∑ b, (Z a b - Xh a b) ^ 2) ↔
        ∃ y : Dual n, X = Xmat Xh y ∧ Fres Xh y = 0 := by
  have hVI {X} (hX : X ∈ doublyStochastic ℝ (Fin (n + 1))) (hmin : ∀ Z ∈ doublyStochastic ℝ (Fin (n + 1)), ∑ a, ∑ b, (X a b - Xh a b) ^ 2 ≤ ∑ a, ∑ b, (Z a b - Xh a b) ^ 2)
      {Z} (hZ : Z ∈ doublyStochastic ℝ (Fin (n + 1))) : ∑ a, ∑ b, (Xh a b - X a b) * (Z a b - X a b) ≤ 0 := by
    set p := ∑ a, ∑ b, (Xh a b - X a b) * (Z a b - X a b); set q := ∑ a, ∑ b, (Z a b - X a b) ^ 2
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! hp; set t := min (1 : ℝ) (p / (q + 1)); have ht0 : 0 < t := lt_min zero_lt_one (div_pos hp (by linarith))
    have hconv := hmin ((1 - t) • X + t • Z) (convex_doublyStochastic hX hZ (sub_nonneg.mpr (min_le_left _ _)) ht0.le (by ring))
    have hexp := sum_sq_sub_eq X ((1 - t) • X + t • Z) Xh
    have h1 : ∑ a, ∑ b, (((1 - t) • X + t • Z) a b - X a b) ^ 2 = t ^ 2 * q := by simp [q, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ a, ∑ b, (Xh a b - X a b) * (((1 - t) • X + t • Z) a b - X a b) = t * p := by simp [p, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hle : t * (q + 1) ≤ p := (le_div_iff₀ (by linarith)).mp (min_le_right _ _); nlinarith
  refine ⟨?_, fun X => ⟨?_, ?_⟩⟩
  · have hK_ne : (doublyStochastic ℝ (Fin (n + 1)) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).Nonempty :=
      ⟨fun _ _ => (n + 1 : ℝ)⁻¹, mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => by positivity, fun _ => by simp [show (n : ℝ) + 1 ≠ 0 by positivity], fun _ => by simp [show (n : ℝ) + 1 ≠ 0 by positivity]⟩⟩
    have hEntry (a b : Fin (n + 1)) : Continuous fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M a b := (continuous_apply b).comp (continuous_apply a)
    have hK_closed : IsClosed (doublyStochastic ℝ (Fin (n + 1)) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
      have hK_eq : (doublyStochastic ℝ (Fin (n + 1)) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
          (⋂ a, ⋂ b, {M | 0 ≤ M a b}) ∩ ((⋂ a, {M | ∑ b, M a b = 1}) ∩ (⋂ b, {M | ∑ a, M a b = 1})) := by ext; simp [mem_doublyStochastic_iff_sum]
      rw [hK_eq]
      exact (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const (hEntry a b)).inter
        ((isClosed_iInter fun a => isClosed_eq (continuous_finsetSum _ fun _ _ => hEntry _ _) continuous_const).inter
        (isClosed_iInter fun b => isClosed_eq (continuous_finsetSum _ fun _ _ => hEntry _ _) continuous_const))
    have hK_comp := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_closed fun M hM a _ b _ => ⟨hM.1 a b, le_one_of_mem_doublyStochastic hM⟩
    obtain ⟨X₀, hX₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ((hEntry a b).sub continuous_const).pow 2).continuousOn
    refine ⟨X₀, ⟨hX₀, fun Z hZ => hmin hZ⟩, fun X ⟨hX, hXm⟩ => ?_⟩
    have hsum : ∑ a, ∑ b, (X a b - X₀ a b) ^ 2 ≤ 0 := by
      have heq : ∑ a, ∑ b, (X a b - X₀ a b) ^ 2 = ∑ a, ∑ b, (Xh a b - X₀ a b) * (X a b - X₀ a b) + ∑ a, ∑ b, (Xh a b - X a b) * (X₀ a b - X a b) := by
        simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      linarith [hVI hX₀ (fun Z hZ => hmin hZ) hX, hVI hX hXm hX₀]
    ext a b; have h1 : ∑ j, (X a j - X₀ a j) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _).mp (le_antisymm hsum (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)) a (Finset.mem_univ a)
    linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h1 b (Finset.mem_univ b))]
  · rintro ⟨hX, hmin⟩
    have hrow_pos (a) : ∃ b, 0 < X a b := by by_contra! h; linarith [Finset.sum_nonpos (s := Finset.univ) fun b _ => h b, (mem_doublyStochastic_iff_sum.mp hX).2.1 a]
    have hcol_pos (b) : ∃ a, 0 < X a b := by by_contra! h; linarith [Finset.sum_nonpos (s := Finset.univ) fun a _ => h a, (mem_doublyStochastic_iff_sum.mp hX).2.2 b]
    let v₀ : Fin (n + 1) ⊕ Fin (n + 1) := .inl (Fin.last n)
    let cost {u v} (p : DWalk X u v) : ℝ := ∑ i, ∑ j, (X i j - Xh i j) * p.Δ i j
    have hcost_app {u v w} (p : DWalk X u v) (q : DWalk X v w) : cost (p.append q) = cost p + cost q := by simp [cost, p.Δ_spec.1 q, mul_add, Finset.sum_add_distrib]
    have hcyc (c : DWalk X v₀ v₀) : 0 ≤ cost c := by
      let negP := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => c.Δ p.1 p.2 < 0
      obtain ⟨ε, hε, hZ_nn⟩ : ∃ ε > 0, ∀ a b, 0 ≤ X a b + ε * c.Δ a b := by
        by_cases hne : negP.Nonempty
        · obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image negP (fun p => X p.1 p.2 / (-c.Δ p.1 p.2)) hne
          have hp₀' := (Finset.mem_filter.mp hp₀).2; have hε := div_pos (c.Δ_spec.2.1 _ _ hp₀') (neg_pos.mpr hp₀')
          refine ⟨_, hε, fun a b => ?_⟩; by_cases h0 : c.Δ a b < 0
          · linarith [(le_div_iff₀ (neg_pos.mpr h0)).mp (hp₀_min (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))]
          · exact add_nonneg (hX.1 a b) (mul_nonneg hε.le (not_lt.mp h0))
        · refine ⟨1, zero_lt_one, fun a b => ?_⟩; have : 0 ≤ c.Δ a b := by by_contra hlt; exact hne ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩⟩
          linarith [hX.1 a b]
      let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a b => X a b + ε * c.Δ a b
      have hZ_ds : Z ∈ doublyStochastic ℝ (Fin (n + 1)) := mem_doublyStochastic_iff_sum.mpr ⟨hZ_nn,
        fun i => by simp [Z, Finset.sum_add_distrib, ← Finset.mul_sum, c.Δ_spec.2.2.1 i, (mem_doublyStochastic_iff_sum.mp hX).2.1 i],
        fun j => by simp [Z, Finset.sum_add_distrib, ← Finset.mul_sum, c.Δ_spec.2.2.2 j, (mem_doublyStochastic_iff_sum.mp hX).2.2 j]⟩
      have hdot : ∑ a, ∑ b, (Xh a b - X a b) * (Z a b - X a b) = -ε * cost c := by
        simp only [Z, add_sub_cancel_left, cost, Finset.mul_sum, neg_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have := hVI hX hmin hZ_ds; rw [hdot] at this; nlinarith
    let S (v : Fin (n + 1) ⊕ Fin (n + 1)) : Set ℝ := Set.range fun w : DWalk X v₀ v => cost w
    have hS_ne (v) : (S v).Nonempty := by rcases v with a | b <;> [exact let ⟨b, hb⟩ := hrow_pos a; ⟨_, .fwd (.bwd hb (.nil _)), rfl⟩; exact ⟨_, .fwd (.nil _), rfl⟩]
    have hS_bdd (v) : BddBelow (S v) := by
      obtain ⟨b₀, hb₀⟩ := hrow_pos (Fin.last n); obtain ⟨bw⟩ : Nonempty (DWalk X v v₀) := by rcases v with a | b <;> [exact ⟨.fwd (.bwd hb₀ (.nil _))⟩; exact let ⟨a, ha⟩ := hcol_pos b; ⟨.bwd ha (.fwd (.bwd hb₀ (.nil _)))⟩]
      exact ⟨-cost bw, by rintro _ ⟨w, rfl⟩; linarith [hcyc (w.append bw), hcost_app w bw]⟩
    let u (v) : ℝ := sInf (S v)
    have hu0 : u v₀ = 0 := le_antisymm (csInf_le (hS_bdd v₀) ⟨.nil v₀, by simp [cost, DWalk.Δ]⟩) (le_csInf (hS_ne v₀) (by rintro _ ⟨w, rfl⟩; exact hcyc w))
    have hfwd (a b) : u (.inr b) - u (.inl a) ≤ X a b - Xh a b := sub_le_comm.mp (le_csInf (hS_ne (.inl a)) (by
      rintro _ ⟨w, rfl⟩; let e : DWalk X (.inl a) (.inr b) := .fwd (.nil _); have h1 := csInf_le (hS_bdd (.inr b)) ⟨w.append e, rfl⟩; have hc : cost e = X a b - Xh a b := by simp [e, cost, DWalk.Δ, ite_and]
      dsimp only [u] at h1 ⊢; linarith [hcost_app w e]))
    have hbwd (a b) (hab : 0 < X a b) : X a b - Xh a b ≤ u (.inr b) - u (.inl a) := le_sub_iff_add_le.mpr (le_csInf (hS_ne (.inr b)) (by
      rintro _ ⟨w, rfl⟩; let e : DWalk X (.inr b) (.inl a) := .bwd hab (.nil _); have h1 := csInf_le (hS_bdd (.inl a)) ⟨w.append e, rfl⟩; have hc : cost e = -(X a b - Xh a b) := by simp [e, cost, DWalk.Δ, ite_and]
      dsimp only [u] at h1 ⊢; linarith [hcost_app w e]))
    let y : Dual n := WithLp.toLp 2 (Sum.elim (fun b => u (.inr b)) (fun r => -u (.inl (Fin.castSucc r))))
    have hY (a b) : Ymat Xh y a b = Xh a b + (u (.inr b) - u (.inl a)) := by
      have hrow : ∑ r : Fin n, (if a = Fin.castSucc r then u (.inl (Fin.castSucc r)) else 0) = u (.inl a) := Fin.lastCases (by simp [hu0, v₀, fun r : Fin n => (Fin.castSucc_ne_last r).symm]) (fun r => by simp [Fin.castSucc_inj]) a
      simp [Ymat, mulVec, dotProduct, transpose_apply, Amat, Fintype.sum_sum_type, y, hrow]; ring
    have hX_eq : X = Xmat Xh y := by
      ext a b; rw [Xmat, hY a b]; rcases (hX.1 a b).eq_or_lt with h0 | hpos <;> [rw [max_eq_right (by linarith [hfwd a b]), h0]; rw [le_antisymm (hfwd a b) (hbwd a b hpos), add_sub_cancel, max_eq_left hpos.le]]
    exact ⟨y, hX_eq, by ext k; simp [Fres, ← hX_eq, ((mem_ds_iff_Amat X).mp hX).2]⟩
  · rintro ⟨y, rfl, hF⟩
    have hA : Amat n *ᵥ (fun p => Xmat Xh y p.1 p.2) = 1 := by rw [← sub_eq_zero]; ext k; exact congrArg (fun v : Dual n => v k) hF
    refine ⟨(mem_ds_iff_Amat _).mpr ⟨fun _ _ => le_max_right _ _, hA⟩, fun Z hZ => ?_⟩
    have hsum0 : ∑ a, ∑ b, ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) * (Z a b - Xmat Xh y a b) = 0 := by
      have hdot : (WithLp.ofLp y) ⬝ᵥ (Amat n *ᵥ ((fun p => Z p.1 p.2) - (fun p => Xmat Xh y p.1 p.2))) = 0 := by rw [mulVec_sub, ((mem_ds_iff_Amat Z).mp hZ).2, hA, sub_self, dotProduct_zero]
      rw [dotProduct_mulVec, ← mulVec_transpose] at hdot; simpa [dotProduct, Fintype.sum_prod_type] using hdot
    have hY : ∑ a, ∑ b, (Xh a b - Xmat Xh y a b) * (Z a b - Xmat Xh y a b) = ∑ a, ∑ b, (Ymat Xh y a b - Xmat Xh y a b) * (Z a b - Xmat Xh y a b) := by
      rw [← sub_eq_zero]; simp_rw [← Finset.sum_sub_distrib, ← sub_mul, sub_sub_sub_cancel_right]; simp [Ymat, neg_mul, hsum0]
    have hle : ∑ a, ∑ b, (Xh a b - Xmat Xh y a b) * (Z a b - Xmat Xh y a b) ≤ 0 := by
      rw [hY]; refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
      rcases le_total 0 (Ymat Xh y a b) with hy | hy <;> [simp [Xmat, max_eq_left hy]; (simp only [Xmat, max_eq_right hy, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg hy (hZ.1 a b))]
    have hq : 0 ≤ ∑ a, ∑ b, (Z a b - Xmat Xh y a b) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sum_sq_sub_eq (Xmat Xh y) Z Xh]
