-- Prove2me | solution 1 for TractableComposite.theorem_2_facet_generation
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T23:38:24.564566+00:00
-- url     : https://prove2.me/submissions/d830db5e-b1ed-4ae9-a520-d26820ad3c56

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Supermodularity_Monotonicity_SupermodularOn
import Definitions.hex_3d.hex_f7.Def_TractableComposite_ip
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_6e.hex_17.Def_TractableComposite_vtx
import Definitions.hex_14.hex_c4.Def_TractableComposite_P
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_47.hex_21.Def_TractableComposite_vertQ
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_fb.hex_10.Def_TractableComposite_ConcaveExtendable
import Definitions.hex_f8.hex_ee.Def_TractableComposite_IsTightFacet
import Definitions.hex_24.hex_10.Def_TractableComposite_IsJTuple
import Definitions.hex_08.hex_c4.Def_TractableComposite_FJ
import Definitions.hex_f2.hex_12.Def_TractableComposite_QJ
import Definitions.hex_60.hex_86.Def_TractableComposite_restrictJ
import Definitions.hex_b7.hex_90.Def_TractableComposite_padJ
import Definitions.hex_d0.hex_be.Def_TractableComposite_gammaJ
import Definitions.hex_c7.hex_20.Def_TractableComposite_AmapJ
import Definitions.hex_54.hex_54.Def_TractableComposite_phiBarJ
import Definitions.hex_4e.hex_6f.Def_TractableComposite_liftS
import Definitions.hex_54.hex_92.Def_TractableComposite_Jof
import Definitions.hex_c6.hex_3c.Def_TractableComposite_IsPolyhedralOn
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_e8.hex_d2.Def_TractableComposite_gridPt
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Definitions.hex_d5.hex_ef.Def_TractableComposite_liftProg
import Definitions.hex_00.hex_1e.Def_TractableComposite_alg1Prog
import Definitions.hex_b2.hex_86.Def_TractableComposite_facetGen
import Theorems.hex_28.hex_6a.Thm_TractableComposite_proposition_2
import Theorems.hex_30.hex_84.Thm_TractableComposite_proposition_4
import Theorems.hex_11.hex_cd.Thm_TractableComposite_lemma_3
import Theorems.hex_8b.hex_45.Thm_TractableComposite_corollary_1
import Theorems.hex_5e.hex_dd.Thm_TractableComposite_corollary_2

open TractableComposite

namespace Thm2Helpers

/-! ## Section 1: `StateM ℕ` primitives & tick-shift invariance -/

private lemma sm_bind {α β : Type} (m : StateM ℕ α) (f : α → StateM ℕ β) (t : ℕ) :
    (m >>= f).run t = (f (m.run t).1).run (m.run t).2 := rfl

private lemma sm_pure {α : Type} (x : α) (t : ℕ) :
    (pure x : StateM ℕ α).run t = (x, t) := rfl

private lemma sm_forIn_nil {α β : Type} (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn ([] : List α) b f).run t = (b, t) := rfl

private lemma sm_forIn_cons {α β : Type} (x : α) (xs : List α) (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn (x :: xs) b f).run t =
      match (f x b).run t with
      | (ForInStep.done b', t') => (b', t')
      | (ForInStep.yield b', t') => (forIn xs b' f).run t' := by
  rw [List.forIn_cons, sm_bind]
  cases (f x b).run t with
  | mk step t' => cases step <;> rfl

private lemma sm_tick (k t : ℕ) : (LNTopology.Hermetization.tick k).run t = ((), t + k) := rfl
private lemma sm_rsub (x y : ℝ) (t : ℕ) : (rsub x y).run t = (x - y, t + 1) := rfl
private lemma sm_radd (x y : ℝ) (t : ℕ) : (radd x y).run t = (x + y, t + 1) := rfl
private lemma sm_rmul (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rmul x y).run t = (x * y, t + 1) := rfl
private lemma sm_rdiv (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rdiv x y).run t = (x / y, t + 1) := rfl
private lemma sm_rle (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rle x y).run t = (decide (x ≤ y), t + 1) := rfl
private lemma sm_req (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.req x y).run t = (decide (x = y), t + 1) := rfl
private lemma sm_phiAt {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℕ) :
    (phiAt φ x).run t = (φ x, t + 1) := rfl

private def TickShift {α : Type} (m : StateM ℕ α) : Prop :=
  ∀ t, m.run t = ((m.run 0).1, t + (m.run 0).2)

private lemma tickShift_pure {α : Type} (x : α) : TickShift (pure x : StateM ℕ α) := by
  intro t; rw [sm_pure, sm_pure]; simp

private lemma tickShift_tick (k : ℕ) : TickShift (LNTopology.Hermetization.tick k) := by
  intro t; simp [sm_tick]

private lemma tickShift_bind {α β : Type} {m : StateM ℕ α} {f : α → StateM ℕ β}
    (hm : TickShift m) (hf : ∀ x, TickShift (f x)) : TickShift (m >>= f) := by
  intro t
  rw [sm_bind, sm_bind, hm t]
  dsimp only
  rw [hf (m.run 0).1 (t + (m.run 0).2), hf (m.run 0).1 (m.run 0).2]
  refine Prod.ext rfl (by omega)

private lemma tickShift_forIn {α β : Type} (xs : List α) (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (hf : ∀ x b, TickShift (f x b)) :
    TickShift (forIn xs b f) := by
  induction xs generalizing b with
  | nil => intro t; rw [sm_forIn_nil, sm_forIn_nil]; simp
  | cons x xs ih =>
    intro t
    rw [sm_forIn_cons, sm_forIn_cons, hf x b t]
    cases h0 : (f x b).run 0 with
    | mk step t0 =>
      cases step with
      | done b' => simp
      | yield b' =>
        dsimp only
        rw [ih b' (t + t0), ih b' t0]
        refine Prod.ext rfl (by omega)

private lemma tickShift_radd (x y : ℝ) : TickShift (radd x y) := by
  intro t; simp [sm_radd]

private lemma tickShift_rsub (x y : ℝ) : TickShift (rsub x y) := by
  intro t; simp [sm_rsub]

private lemma tickShift_rmul (x y : ℝ) : TickShift (LNTopology.Hermetization.rmul x y) := by
  intro t; simp [sm_rmul]

private lemma tickShift_rdiv (x y : ℝ) : TickShift (LNTopology.Hermetization.rdiv x y) := by
  intro t; simp [sm_rdiv]

private lemma tickShift_rle (x y : ℝ) : TickShift (LNTopology.Hermetization.rle x y) := by
  intro t; simp [sm_rle]

private lemma tickShift_phiAt {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    TickShift (phiAt φ x) := by
  intro t; simp [sm_phiAt]

private lemma tickShift_mergeTwo {d n : ℕ} (z : Fin d → Fin (n + 1) → ℝ)
    (xs ys : List (Fin d × Fin (n + 1))) : TickShift (mergeTwo z xs ys) := by
  induction hlen : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | h m ih =>
    cases xs with
    | nil =>
      unfold mergeTwo
      exact tickShift_bind (tickShift_tick 1) (fun _ => tickShift_pure ys)
    | cons x xs' =>
      cases ys with
      | nil =>
        unfold mergeTwo
        exact tickShift_bind (tickShift_tick 1) (fun _ => tickShift_pure (x :: xs'))
      | cons y ys' =>
        unfold mergeTwo
        apply tickShift_bind (tickShift_rle _ _)
        intro takeLeft
        cases takeLeft with
        | true =>
          simp only [↓reduceIte]
          apply tickShift_bind
            (ih (xs'.length + (y :: ys').length) (by simp at hlen ⊢; omega) xs' (y :: ys') rfl)
          intro r; exact tickShift_pure (x :: r)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply tickShift_bind
            (ih ((x :: xs').length + ys'.length) (by simp at hlen ⊢; omega) (x :: xs') ys' rfl)
          intro r; exact tickShift_pure (y :: r)

private lemma tickShift_mergeRange {d n : ℕ} (z : Fin d → Fin (n + 1) → ℝ) :
    ∀ len lo, TickShift (mergeRange z lo len) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro lo
    unfold mergeRange
    by_cases hlen : len ≤ 1
    · rw [dif_pos hlen]
      apply tickShift_bind (tickShift_tick 1)
      intro _
      by_cases hc : lo < d ∧ len = 1
      · rw [dif_pos hc]
        apply tickShift_bind
        · apply tickShift_forIn
          intro _ _
          exact tickShift_bind (tickShift_tick 1) (fun _ => tickShift_pure _)
        · intro _; exact tickShift_pure _
      · rw [dif_neg hc]; exact tickShift_pure []
    · rw [dif_neg hlen]
      apply tickShift_bind (ih (len / 2) (by omega) lo)
      intro l
      apply tickShift_bind (ih (len - len / 2) (by omega) (lo + len / 2))
      intro r
      exact tickShift_mergeTwo z l r

private lemma tickShift_alg1Prog {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (s : Fin d → Fin (n + 1) → ℝ) :
    TickShift (alg1Prog a φ s) := by
  unfold alg1Prog
  apply tickShift_bind
  · apply tickShift_forIn; intro i z
    apply tickShift_bind (tickShift_tick 1); intro _
    apply tickShift_bind
    · apply tickShift_forIn; intro j z'
      apply tickShift_bind (tickShift_tick 1); intro _
      by_cases hj : j.val = 0
      · rw [dif_pos hj]; exact tickShift_pure _
      · rw [dif_neg hj]
        exact tickShift_bind (tickShift_rsub _ _) fun _ =>
          tickShift_bind (tickShift_rsub _ _) fun _ =>
            tickShift_bind (tickShift_rdiv _ _) fun _ => tickShift_pure _
    · intro _; exact tickShift_pure _
  intro z
  apply tickShift_bind (tickShift_mergeRange z d 0)
  intro order
  apply tickShift_bind (tickShift_phiAt φ _)
  intro φ₀
  apply tickShift_bind
  · apply tickShift_forIn; intro e st
    exact tickShift_bind (tickShift_tick 1) fun _ =>
      tickShift_bind (tickShift_phiAt φ _) fun _ =>
        tickShift_bind (tickShift_rsub _ _) fun _ =>
          tickShift_bind (tickShift_rsub _ _) fun _ =>
            tickShift_bind (tickShift_rdiv _ _) fun _ => tickShift_pure _
  intro st
  apply tickShift_bind
  · apply tickShift_forIn; intro i α
    apply tickShift_bind (tickShift_tick 1); intro _
    apply tickShift_bind
    · apply tickShift_forIn; intro j α'
      apply tickShift_bind (tickShift_tick 1); intro _
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]; exact tickShift_pure _
      · rw [if_neg hj0]
        by_cases hjn : j.val < n
        · rw [dif_pos hjn]
          exact tickShift_bind (tickShift_rsub _ _) fun _ => tickShift_pure _
        · rw [dif_neg hjn]; exact tickShift_pure _
    · intro _; exact tickShift_pure _
  intro α
  apply tickShift_bind
  · apply tickShift_forIn; intro i r
    apply tickShift_bind (tickShift_tick 1); intro _
    apply tickShift_bind
    · apply tickShift_forIn; intro j r'
      exact tickShift_bind (tickShift_tick 1) fun _ =>
        tickShift_bind (tickShift_rmul _ _) fun _ =>
          tickShift_bind (tickShift_radd _ _) fun _ => tickShift_pure _
    · intro _; exact tickShift_pure _
  intro acc
  exact tickShift_bind (tickShift_rsub _ _) fun _ => tickShift_pure _

/-! ## Section 2: Polyhedrality of `concOn (Q a) (phiBar φ)` via Corollary 1 & Proposition 4 -/

private lemma mem_convexHull_range_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {v : Fin m → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin m → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • v k := by
  classical
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, w', z', hw', hsum', hz', hcm⟩ := hx
  let f : ι → Fin m := fun idx =>
    if h : idx ∈ t then Classical.choose (hz' idx h) else ⟨0, by omega⟩
  let W : Fin m → ℝ := fun k => ∑ idx ∈ t.filter (fun idx => f idx = k), w' idx
  refine ⟨W, ?_, ?_, ?_⟩
  · intro k; exact Finset.sum_nonneg fun idx hidx => hw' idx (Finset.mem_filter.mp hidx).1
  · dsimp [W]
    rw [Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    exact hsum'
  · rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hsum']
    have hterm : ∀ idx ∈ t, w' idx • z' idx = w' idx • v (f idx) := by
      intro idx hidx; congr 1; dsimp [f]; rw [dif_pos hidx]
      exact (Classical.choose_spec (hz' idx hidx)).symm
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro k _
    dsimp [W]; rw [Finset.sum_smul]
    apply Finset.sum_congr rfl; intro idx hidx
    rw [(Finset.mem_filter.mp hidx).2]

private lemma stairVtx_mem_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (π : Fin (d * n) → Fin d) (k : ℕ) :
    stairVtx (vtx a) π k ∈ Q a := by
  intro i; exact subset_convexHull ℝ (Set.range (vtx a i)) ⟨gridPt π k i, rfl⟩

private lemma affine_ip_comb {d n m : ℕ} (α : Fin d → Fin (n + 1) → ℝ) (b : ℝ)
    (w : Fin m → ℝ) (hw1 : ∑ k, w k = 1) (p : Fin m → Fin d → Fin (n + 1) → ℝ) :
    ip α (∑ k, w k • p k) + b = ∑ k, w k * (ip α (p k) + b) := by
  unfold ip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw1, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma concOn_Q_isPolyhedral {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (hext : ConcaveExtendable (Q a) (vertQ a) (phiBar φ))
    (hsup : Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a)) :
    IsPolyhedralOn (Q a) (concOn (Q a) (phiBar φ)) := by
  classical
  have hp4 := proposition_4 hd hn a ha φ hφ hext hsup
  obtain ⟨_, hC1⟩ := corollary_1
  let Mov := {π : Fin (d * n) → Fin d // IsMovement π}
  let m := Fintype.card Mov
  let e : Fin m ≃ Mov := (Fintype.equivFin Mov).symm
  let N : ℝ := ((d * n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  let w0 : Fin (d * n + 1) → ℝ := fun _ => 1 / N
  have hw0_pos : ∀ k, 0 < w0 k := fun _ => by positivity
  have hw0_nonneg : ∀ k, 0 ≤ w0 k := fun k => (hw0_pos k).le
  have hw0_sum : ∑ k : Fin (d * n + 1), w0 k = 1 := by
    simp only [w0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv, one_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  let bary : Mov → Fin d → Fin (n + 1) → ℝ := fun π =>
    ∑ k : Fin (d * n + 1), w0 k • stairVtx (vtx a) π.1 k.val
  have hbary_Q : ∀ π : Mov, bary π ∈ Q a := by
    intro π i
    have hcvx : Convex ℝ (convexHull ℝ (Set.range (vtx a i))) := convex_convexHull ℝ _
    have hi : bary π i = ∑ k : Fin (d * n + 1), w0 k • stairVtx (vtx a) π.1 k.val i := by
      ext j; simp [bary, Finset.sum_apply]
    rw [hi]
    exact hcvx.sum_mem (fun k _ => hw0_nonneg k) hw0_sum (fun k _ => stairVtx_mem_Q a π.1 k.val i)
  let α : Fin m → Fin d → Fin (n + 1) → ℝ := fun r =>
    ((alg1Prog a φ (bary (e r))).run 0).1.1
  let β : Fin m → ℝ := fun r =>
    ((alg1Prog a φ (bary (e r))).run 0).1.2
  refine ⟨m, α, β, ?_, ?_⟩
  · intro r s hs
    exact (hC1 d n hd hn a ha φ hφ hext hsup (bary (e r)) (hbary_Q (e r))).2.1 s hs
  · intro s hs
    obtain ⟨π, hπ, hs_mem⟩ := hp4.1 s hs
    let r : Fin m := e.symm ⟨π, hπ⟩
    have her : e r = ⟨π, hπ⟩ := e.apply_symm_apply _
    refine ⟨r, ?_⟩
    have hfac := (hC1 d n hd hn a ha φ hφ hext hsup (bary (e r)) (hbary_Q (e r))).2
    have hvalid_r : ∀ s' ∈ Q a, concOn (Q a) (phiBar φ) s' ≤ ip (α r) s' + β r := hfac.1
    have htight_r : concOn (Q a) (phiBar φ) (bary ⟨π, hπ⟩) = ip (α r) (bary ⟨π, hπ⟩) + β r := by
      simpa [her, α, β] using hfac.2.1.2
    -- Every vertex of Υ_π is tight for (α r, β r)
    have hvtx_le : ∀ k : Fin (d * n + 1),
        phiBar φ (stairVtx (vtx a) π k.val) ≤ ip (α r) (stairVtx (vtx a) π k.val) + β r := by
      intro k
      have hsingle : stairVtx (vtx a) π k.val =
          ∑ j : Fin (d * n + 1), (if j = k then (1 : ℝ) else 0) • stairVtx (vtx a) π j.val := by
        simp
      have hconc_k : concOn (Q a) (phiBar φ) (stairVtx (vtx a) π k.val) =
          phiBar φ (stairVtx (vtx a) π k.val) := by
        rw [hsingle, hp4.2 π hπ (fun j => if j = k then 1 else 0)
          (fun j => by split_ifs <;> norm_num) (by simp)]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hsingle]
      rw [← hconc_k]
      exact hvalid_r _ (stairVtx_mem_Q a π k.val)
    have hsum_eq : ∑ k : Fin (d * n + 1),
        w0 k * ((ip (α r) (stairVtx (vtx a) π k.val) + β r) - phiBar φ (stairVtx (vtx a) π k.val)) = 0 := by
      have h1 : ∑ k : Fin (d * n + 1), w0 k * phiBar φ (stairVtx (vtx a) π k.val) =
          concOn (Q a) (phiBar φ) (bary ⟨π, hπ⟩) :=
        (hp4.2 π hπ w0 hw0_nonneg hw0_sum).symm
      have h2 : ∑ k : Fin (d * n + 1), w0 k * (ip (α r) (stairVtx (vtx a) π k.val) + β r) =
          ip (α r) (bary ⟨π, hπ⟩) + β r :=
        (affine_ip_comb (α r) (β r) w0 hw0_sum _).symm
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, htight_r, sub_self]
    have hvtx_eq : ∀ k : Fin (d * n + 1),
        phiBar φ (stairVtx (vtx a) π k.val) = ip (α r) (stairVtx (vtx a) π k.val) + β r := by
      intro k
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hw0_nonneg j) (sub_nonneg.mpr (hvtx_le j)))).mp hsum_eq k (Finset.mem_univ k)
      have hsub0 : (ip (α r) (stairVtx (vtx a) π k.val) + β r) -
          phiBar φ (stairVtx (vtx a) π k.val) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (hw0_pos k).ne'
      linarith
    obtain ⟨w, hw0, hw1, hs_eq⟩ := mem_convexHull_range_fin (Nat.succ_pos (d * n)) hs_mem
    rw [hs_eq, hp4.2 π hπ w hw0 hw1, affine_ip_comb (α r) (β r) w hw1]
    apply Finset.sum_congr rfl; intro k _
    rw [hvtx_eq k]

/-! ## Section 3: `IsJTuple (Jof a u)` and `AmapJ` linear bijection `QJ a J ≃ FJ a J` -/

private lemma liftS_bddAbove {d n : ℕ} (a u : Fin d → Fin (n + 1) → ℝ) (i : Fin d) (j : Fin (n + 1)) :
    BddAbove {y : ℝ | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∑ k, w k * a i k = a i j ∧ y = ∑ k, w k * u i k} := by
  refine ⟨∑ k : Fin (n + 1), |u i k|, ?_⟩
  rintro y ⟨w, hw0, hw1, _, rfl⟩
  have hwk_le : ∀ k : Fin (n + 1), w k ≤ 1 := fun k => by
    calc w k ≤ ∑ k' : Fin (n + 1), w k' := Finset.single_le_sum (fun k' _ => hw0 k') (Finset.mem_univ k)
      _ = 1 := hw1
  calc ∑ k : Fin (n + 1), w k * u i k
      ≤ ∑ k : Fin (n + 1), w k * |u i k| :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hw0 k)
    _ ≤ ∑ k : Fin (n + 1), 1 * |u i k| :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hwk_le k) (abs_nonneg _)
    _ = ∑ k : Fin (n + 1), |u i k| := by simp

private lemma isJTuple_Jof {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) (u : Fin d → Fin (n + 1) → ℝ) :
    IsJTuple (Jof a u) := by
  classical
  intro i
  constructor
  · simp only [Jof, Finset.mem_filter, Finset.mem_univ, true_and]
    apply le_antisymm
    · apply le_csSup (liftS_bddAbove a u i 0)
      refine ⟨fun k => if k = 0 then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
    · apply csSup_le
      · exact ⟨u i 0, fun k => if k = 0 then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
      · rintro y ⟨w, hw0, hw1, hwa, rfl⟩
        have hsum0 : ∑ k : Fin (n + 1), w k * (a i k - a i 0) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwa, hw1, one_mul, sub_self]
        have hw_zero : ∀ k : Fin (n + 1), k ≠ 0 → w k = 0 := by
          intro k hk
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
            mul_nonneg (hw0 k') (sub_nonneg.mpr (ha i |>.monotone (Fin.zero_le k'))))).mp hsum0 k (Finset.mem_univ k)
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr (ha i (Fin.pos_of_ne_zero hk))).ne'
        have hw_at0 : w 0 = 1 := by
          rw [← hw1, Finset.sum_eq_single 0]
          · intro k _ hk; exact hw_zero k hk
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [Finset.sum_eq_single 0]
        · rw [hw_at0, one_mul]
        · intro k _ hk; rw [hw_zero k hk, zero_mul]
        · intro h; exact absurd (Finset.mem_univ 0) h
  · simp only [Jof, Finset.mem_filter, Finset.mem_univ, true_and]
    apply le_antisymm
    · apply le_csSup (liftS_bddAbove a u i (Fin.last n))
      refine ⟨fun k => if k = Fin.last n then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
    · apply csSup_le
      · exact ⟨u i (Fin.last n), fun k => if k = Fin.last n then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp, by simp, by simp⟩
      · rintro y ⟨w, hw0, hw1, hwa, rfl⟩
        have hsum0 : ∑ k : Fin (n + 1), w k * (a i (Fin.last n) - a i k) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwa, hw1, one_mul, sub_self]
        have hw_zero : ∀ k : Fin (n + 1), k ≠ Fin.last n → w k = 0 := by
          intro k hk
          have hlt : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) hk
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
            mul_nonneg (hw0 k') (sub_nonneg.mpr (ha i |>.monotone (Fin.le_last k'))))).mp hsum0 k (Finset.mem_univ k)
          exact (mul_eq_zero.mp h0).resolve_right (sub_pos.mpr (ha i hlt)).ne'
        have hw_atn : w (Fin.last n) = 1 := by
          rw [← hw1, Finset.sum_eq_single (Fin.last n)]
          · intro k _ hk; exact hw_zero k hk
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_single (Fin.last n)]
        · rw [hw_atn, one_mul]
        · intro k _ hk; rw [hw_zero k hk, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma bracket_props {n : ℕ} (Ji : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ Ji) (hn : Fin.last n ∈ Ji) {j : Fin (n + 1)} (hj : j ∉ Ji) :
    let l := (Ji.filter (· ≤ j)).sup id
    let r := (Ji.filter (j ≤ ·)).inf id
    l ∈ Ji ∧ l < j ∧ (∀ k ∈ Ji, k ≤ j → k ≤ l) ∧
    r ∈ Ji ∧ j < r ∧ (∀ k ∈ Ji, j ≤ k → r ≤ k) := by
  intro l r
  have hl_ne : (Ji.filter (· ≤ j)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, Fin.zero_le j⟩⟩
  have hr_ne : (Ji.filter (j ≤ ·)).Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨hn, Fin.le_last j⟩⟩
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup _ hl_ne id
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf _ hr_ne id
  have hl_eq : l = l₀ := hl₀_eq
  have hr_eq : r = r₀ := hr₀_eq
  have hl_mem : l ∈ Ji := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).1
  have hl_le : l ≤ j := hl_eq ▸ (Finset.mem_filter.mp hl₀_mem).2
  have hr_mem : r ∈ Ji := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).1
  have hr_ge : j ≤ r := hr_eq ▸ (Finset.mem_filter.mp hr₀_mem).2
  refine ⟨hl_mem, lt_of_le_of_ne hl_le (fun h => hj (h ▸ hl_mem)), ?_,
    hr_mem, lt_of_le_of_ne hr_ge (fun h => hj (h ▸ hr_mem)), ?_⟩
  · intro k hk hkj; exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk, hkj⟩)
  · intro k hk hjk; exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hk, hjk⟩)

private noncomputable def amapLin {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) :
    ((i : Fin d) → J i → ℝ) →ₗ[ℝ] (Fin d → Fin (n + 1) → ℝ) where
  toFun := AmapJ a J
  map_add' y₁ y₂ := by
    funext i j
    unfold AmapJ gammaJ padJ
    by_cases hj : j ∈ J i
    · simp [hj]
    · simp only [if_neg hj, dif_neg hj, Pi.add_apply]
      split_ifs <;> ring
  map_smul' c y := by
    funext i j
    unfold AmapJ gammaJ padJ
    by_cases hj : j ∈ J i
    · simp [hj]
    · simp only [if_neg hj, dif_neg hj, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

private lemma restrictJ_AmapJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (y : (i : Fin d) → J i → ℝ) :
    restrictJ J (AmapJ a J y) = y := by
  funext i j
  simp [restrictJ, AmapJ, gammaJ, padJ, j.2]

private lemma amapLin_injective {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) : Function.Injective (amapLin a J) := by
  intro y₁ y₂ h
  have := congrArg (restrictJ J) h
  simpa [amapLin, restrictJ_AmapJ] using this

private lemma AmapJ_row_vtx {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J) (i : Fin d) (k : J i) (j : Fin (n + 1)) :
    gammaJ a J (padJ J (fun i' (l : J i') => a i' (min l.1 (if i' = i then k.1 else 0)))) i j =
      vtx a i k.1 j := by
  unfold gammaJ padJ vtx
  by_cases hj : j ∈ J i
  · simp [hj]
  · rw [if_neg hj]
    obtain ⟨hl_mem, hl_lt, hl_max, hr_mem, hr_gt, hr_min⟩ :=
      bracket_props (J i) (hJ i).1 (hJ i).2 hj
    set l := ((J i).filter (· ≤ j)).sup id
    set r := ((J i).filter (j ≤ ·)).inf id
    set γ := (a i j - a i l) / (a i r - a i l)
    simp only [dif_pos hl_mem, dif_pos hr_mem, ↓reduceIte]
    have hden : a i r - a i l ≠ 0 := (sub_pos.mpr (ha i (hl_lt.trans hr_gt))).ne'
    rcases le_total k.1 j with hkj | hjk
    · have hkl : k.1 ≤ l := hl_max k.1 k.2 hkj
      rw [min_eq_right hkl, min_eq_right (hkl.trans (hl_lt.trans hr_gt).le),
        min_eq_right (hkl.trans hl_lt.le)]; ring
    · have hrk : r ≤ k.1 := hr_min k.1 k.2 hjk
      rw [min_eq_left ((hl_lt.trans hr_gt).le.trans hrk), min_eq_left hrk,
        min_eq_left (hr_gt.le.trans hrk)]
      field_simp [hden]; ring

private lemma AmapJ_mem_FJ {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {y : (i : Fin d) → J i → ℝ} (hy : y ∈ QJ a J) :
    AmapJ a J y ∈ FJ a J := by
  intro i
  let fRow : (J i → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun yi j =>
        if h : j ∈ J i then yi ⟨j, h⟩ else
          let l := ((J i).filter (· ≤ j)).sup id
          let r := ((J i).filter (j ≤ ·)).inf id
          let γ := (a i j - a i l) / (a i r - a i l)
          (1 - γ) * (if hl : l ∈ J i then yi ⟨l, hl⟩ else 0) +
            γ * (if hr : r ∈ J i then yi ⟨r, hr⟩ else 0)
      map_add' := fun x₁ x₂ => by
        ext j; by_cases h : j ∈ J i
        · simp [h]
        · simp [h]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext j; by_cases h : j ∈ J i
        · simp [h]
        · simp [h]; split_ifs <;> ring }
  have hrow_eq : AmapJ a J y i = fRow (y i) := by
    ext j; unfold AmapJ gammaJ padJ; dsimp [fRow]
    by_cases h : j ∈ J i <;> simp [h]
  rw [hrow_eq]
  have hmem : fRow (y i) ∈ fRow '' convexHull ℝ (Set.range fun k : J i => fun l : J i => a i (min l.1 k.1)) :=
    ⟨y i, hy i, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  refine ⟨k.1, k.2, ?_⟩
  ext j
  have := AmapJ_row_vtx ha hJ i k j
  rw [← this]
  unfold gammaJ padJ; dsimp [fRow]
  by_cases h : j ∈ J i <;> simp [h]

private lemma AmapJ_restrictJ_eq {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    AmapJ a J (restrictJ J s) = s := by
  funext i
  let gRow : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun si j =>
        if j ∈ J i then si j else
          let l := ((J i).filter (· ≤ j)).sup id
          let r := ((J i).filter (j ≤ ·)).inf id
          let γ := (a i j - a i l) / (a i r - a i l)
          (1 - γ) * si l + γ * si r
      map_add' := fun x₁ x₂ => by
        ext j; by_cases h : j ∈ J i
        · simp [h]
        · simp [h]; ring
      map_smul' := fun c x => by
        ext j; by_cases h : j ∈ J i
        · simp [h]
        · simp [h]; ring }
  have hrow_eq : AmapJ a J (restrictJ J s) i = gRow (s i) := by
    ext j; unfold AmapJ gammaJ padJ restrictJ; dsimp [gRow]
    by_cases hj : j ∈ J i
    · simp [hj]
    · obtain ⟨hl_mem, _, _, hr_mem, _, _⟩ := bracket_props (J i) (hJ i).1 (hJ i).2 hj
      simp [hj, hl_mem, hr_mem]
  rw [hrow_eq]
  have hfix : ∀ v ∈ convexHull ℝ (vtx a i '' (J i : Set (Fin (n + 1)))), gRow v = v := by
    intro v hv
    rw [convexHull_eq] at hv
    obtain ⟨ι, t, w, z, _, hw1, hz, hcm⟩ := hv
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
    apply Finset.sum_congr rfl; intro idx hidx
    rw [LinearMap.map_smul]
    congr 1
    obtain ⟨k, hk, hzk⟩ := hz idx hidx
    rw [← hzk]
    ext j
    have := AmapJ_row_vtx ha hJ i ⟨k, hk⟩ j
    rw [← this]
    unfold gammaJ padJ vtx; dsimp [gRow]
    by_cases hj : j ∈ J i
    · simp [hj]
    · obtain ⟨hl_mem, _, _, hr_mem, _, _⟩ := bracket_props (J i) (hJ i).1 (hJ i).2 hj
      simp [hj, hl_mem, hr_mem]
  exact hfix (s i) (hs i)

private lemma restrictJ_mem_QJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    restrictJ J s ∈ QJ a J := by
  intro i
  let rRow : (Fin (n + 1) → ℝ) →ₗ[ℝ] (J i → ℝ) :=
    { toFun := fun v j => v j.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hmem : rRow (s i) ∈ rRow '' convexHull ℝ (vtx a i '' (J i : Set (Fin (n + 1)))) :=
    ⟨s i, hs i, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  exact ⟨⟨k, hk⟩, by ext l; rfl⟩

private lemma AmapJ_image_QJ {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J) :
    AmapJ a J '' QJ a J = FJ a J := by
  ext s; constructor
  · rintro ⟨y, hy, rfl⟩; exact AmapJ_mem_FJ ha hJ hy
  · intro hs; exact ⟨restrictJ J s, restrictJ_mem_QJ a J hs, AmapJ_restrictJ_eq ha hJ hs⟩

private lemma finrank_vectorSpan_image_inj {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (L : E₁ →ₗ[ℝ] E₂) (hL : Function.Injective L) (S : Set E₁) :
    Module.finrank ℝ (vectorSpan ℝ (L '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (L '' S) = Submodule.map L (vectorSpan ℝ S) := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext v; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub L x y⟩
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, L y, ⟨y, hy, rfl⟩, (map_sub L x y).symm⟩
  rw [hmap]
  exact (Submodule.equivMapOfInjective L hL (vectorSpan ℝ S)).symm.finrank_eq

/-! ## Section 4: `facetGen` loops — exact output & tick bound -/

private lemma inJ_inner_loop_spec {d n : ℕ} (u s : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (b0 : Fin d → Fin (n + 1) → Bool) (t : ℕ) :
    let res := (forIn js b0 fun (j : Fin (n + 1)) (b : Fin d → Fin (n + 1) → Bool) => do
      LNTopology.Hermetization.tick 1
      let e ← LNTopology.Hermetization.req (u i j) (s i j)
      pure (ForInStep.yield (Function.update b i (Function.update (b i) j e)))).run t
    res.2 = t + 2 * js.length ∧
    ∀ i' j', res.1 i' j' = if i' = i ∧ j' ∈ js then decide (u i j' = s i j') else b0 i' j' := by
  induction js generalizing b0 t with
  | nil => rw [sm_forIn_nil]; exact ⟨by simp, fun _ _ => by simp⟩
  | cons j js ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_req, sm_pure]
    set b1 := Function.update b0 i (Function.update (b0 i) j (decide (u i j = s i j)))
    have hsub := ih b1 (t + 1 + 1)
    refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
    intro i' j'
    rw [hsub.2 i' j']
    by_cases hcond : i' = i ∧ j' ∈ js
    · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2⟩]
    · rw [if_neg hcond]
      by_cases hcur : i' = i ∧ j' = j
      · rcases hcur with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, List.mem_cons_self ..⟩]; simp [b1]
      · have hnot : ¬ (i' = i ∧ j' ∈ j :: js) := by
          rintro ⟨rfl, hm⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hcur ⟨rfl, rfl⟩
          · exact hcond ⟨rfl, hm'⟩
        rw [if_neg hnot]; dsimp [b1]
        by_cases hi' : i' = i
        · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
        · simp [Function.update, hi']

private lemma inJ_outer_loop_spec {d n : ℕ} (u s : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (b0 : Fin d → Fin (n + 1) → Bool) (t : ℕ) :
    let res := (forIn is b0 fun (i : Fin d) (b : Fin d → Fin (n + 1) → Bool) => do
      LNTopology.Hermetization.tick 1
      let b ← forIn (List.finRange (n + 1)) b fun (j : Fin (n + 1)) (b : Fin d → Fin (n + 1) → Bool) => do
        LNTopology.Hermetization.tick 1
        let e ← LNTopology.Hermetization.req (u i j) (s i j)
        pure (ForInStep.yield (Function.update b i (Function.update (b i) j e)))
      pure (ForInStep.yield b)).run t
    res.2 = t + is.length * (1 + 2 * (n + 1)) ∧
    ∀ i' j', res.1 i' j' = if i' ∈ is then decide (u i' j' = s i' j') else b0 i' j' := by
  induction is generalizing b0 t with
  | nil => rw [sm_forIn_nil]; exact ⟨by simp, fun _ _ => by simp⟩
  | cons i is ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    have hinner := inJ_inner_loop_spec u s i (List.finRange (n + 1)) b0 (t + 1)
    set res1 := (forIn (List.finRange (n + 1)) b0 fun (j : Fin (n + 1)) (b : Fin d → Fin (n + 1) → Bool) => do
      LNTopology.Hermetization.tick 1
      let e ← LNTopology.Hermetization.req (u i j) (s i j)
      pure (ForInStep.yield (Function.update b i (Function.update (b i) j e)))).run (t + 1)
    have hsub := ih res1.1 res1.2
    refine ⟨?_, ?_⟩
    · have ht1 : res1.2 = t + 1 + 2 * (n + 1) := by simpa [List.length_finRange] using hinner.1
      have ht2 := hsub.1; simp only [List.length_cons]; linarith
    · intro i' j'
      rw [hsub.2 i' j', hinner.2 i' j']
      by_cases hm : i' ∈ is
      · rw [if_pos hm, if_pos (List.mem_cons_of_mem i hm)]
      · rw [if_neg hm]
        by_cases hi' : i' = i
        · subst hi'; simp
        · rw [if_neg (fun h => hi' h.1), if_neg (by
            intro h; rcases List.mem_cons.mp h with rfl | h'
            · exact hi' rfl
            · exact hm h')]

private lemma rtl_loop_spec {n : ℕ} (Ji : Finset (Fin (n + 1))) (hn_mem : Fin.last n ∈ Ji)
    (inJi : Fin (n + 1) → Bool) (hinJi : ∀ j, inJi j = true ↔ j ∈ Ji)
    (k : ℕ) (hk : k ≤ n + 1)
    (nxt0 : Fin (n + 1) → Fin (n + 1)) (cur0 : Fin (n + 1))
    (hcur0 : cur0 = if hk0 : k = 0 then Fin.last n else (Ji.filter (⟨n + 1 - k, by omega⟩ ≤ ·)).inf id)
    (hnxt0 : ∀ j : Fin (n + 1), n + 1 - k ≤ j.val → nxt0 j = (Ji.filter (j ≤ ·)).inf id)
    (t : ℕ) :
    let prog : StateM ℕ (Fin (n + 1) → Fin (n + 1)) := do
      let mut nxt := nxt0
      let mut cur := cur0
      for jj in (List.range (n + 1)).drop k do
        LNTopology.Hermetization.tick 1
        let j : Fin (n + 1) := ⟨n - jj, by omega⟩
        if inJi j then cur := j
        nxt := Function.update nxt j cur
      return nxt
    let res := prog.run t
    res.2 = t + (n + 1 - k) ∧
    ∀ j : Fin (n + 1), res.1 j = (Ji.filter (j ≤ ·)).inf id := by
  induction hrem : n + 1 - k generalizing k nxt0 cur0 t with
  | zero =>
    have hkeq : k = n + 1 := by omega
    subst hkeq
    have hdrop : (List.range (n + 1)).drop (n + 1) = [] := by
      rw [List.drop_eq_nil_iff, List.length_range]
    dsimp only
    rw [hdrop, sm_bind, sm_forIn_nil, sm_pure]
    refine ⟨by simp, ?_⟩
    intro j; exact hnxt0 j (by omega)
  | succ rem ih =>
    have hk_lt : k < n + 1 := by omega
    have hdrop : (List.range (n + 1)).drop k = k :: (List.range (n + 1)).drop (k + 1) := by
      have hk_len : k < (List.range (n + 1)).length := by simp; omega
      rw [List.drop_eq_getElem_cons hk_len]
      simp
    dsimp only
    rw [hdrop, sm_bind, sm_forIn_cons]
    simp only [sm_bind, sm_tick, sm_pure]
    set j : Fin (n + 1) := ⟨n - k, by omega⟩
    set cur1 := if inJi j then j else cur0
    have hcur1_eq : cur1 = (Ji.filter (j ≤ ·)).inf id := by
      dsimp only [cur1]
      by_cases hj : j ∈ Ji
      · rw [if_pos ((hinJi j).mpr hj)]
        apply le_antisymm
        · exact Finset.le_inf fun x hx => (Finset.mem_filter.mp hx).2
        · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hj, le_refl j⟩)
      · have hfalse : inJi j = false := Bool.eq_false_iff.mpr (fun h => hj ((hinJi j).mp h))
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hk_ne0 : k ≠ 0 := by
          intro h0; subst h0
          have hj_last : j = Fin.last n := by ext; simp [j]
          exact hj (hj_last ▸ hn_mem)
        rw [hcur0, dif_neg hk_ne0]
        congr 1; ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hle⟩
          refine ⟨hx, Fin.le_iff_val_le_val.mpr ?_⟩
          have : n + 1 - k ≤ x.val := hle
          dsimp [j]; omega
        · rintro ⟨hx, hle⟩
          refine ⟨hx, Fin.le_iff_val_le_val.mpr ?_⟩
          have hne : x ≠ j := fun h => hj (h ▸ hx)
          have hv : x.val ≠ n - k := fun h => hne (Fin.ext (by simpa [j] using h))
          have h1 : n - k ≤ x.val := hle
          simp; omega
    set nxt1 := Function.update nxt0 j cur1
    have hnxt1 : ∀ j' : Fin (n + 1), n + 1 - (k + 1) ≤ j'.val → nxt1 j' = (Ji.filter (j' ≤ ·)).inf id := by
      intro j' hj'
      by_cases heq : j' = j
      · subst heq; simp [nxt1, hcur1_eq]
      · simp only [nxt1, Function.update, dif_neg heq]
        apply hnxt0 j'
        have hv : j'.val ≠ n - k := fun h => heq (Fin.ext (by simpa [j] using h))
        omega
    have hcur1' : cur1 = if hk1 : k + 1 = 0 then Fin.last n
        else (Ji.filter (⟨n + 1 - (k + 1), by omega⟩ ≤ ·)).inf id := by
      rw [dif_neg (Nat.succ_ne_zero k)]
      have hj_eq : (⟨n + 1 - (k + 1), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp [j])
      rw [hj_eq, hcur1_eq]
    have hsub := ih (k + 1) (by omega) nxt1 cur1 hcur1' hnxt1 (t + 1) (by omega)
    have hstep_if : (if inJi j = true then
        pure (ForInStep.yield (Function.update nxt0 j j, j))
      else
        pure (ForInStep.yield (Function.update nxt0 j cur0, cur0)) :
        StateM ℕ (ForInStep ((Fin (n + 1) → Fin (n + 1)) × Fin (n + 1)))).run (t + 1) =
        (ForInStep.yield (nxt1, cur1), t + 1) := by
      by_cases h : inJi j = true
      · simp only [h, ↓reduceIte]
        have : cur1 = j := by simp [cur1, h]
        rw [show nxt1 = Function.update nxt0 j j by simp [nxt1, this], this]; rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have : cur1 = cur0 := by simp [cur1, h]
        rw [show nxt1 = Function.update nxt0 j cur0 by simp [nxt1, this], this]; rfl
    rw [hstep_if]
    dsimp only at hsub ⊢
    rw [sm_bind] at hsub
    simp only [sm_pure] at hsub
    exact ⟨by have := hsub.1; omega, hsub.2⟩

private lemma sum_update_add {n : ℕ} (f v : Fin (n + 1) → ℝ) (p : Fin (n + 1)) (c : ℝ) :
    ∑ k : Fin (n + 1), Function.update f p (f p + c) k * v k =
      (∑ k : Fin (n + 1), f k * v k) + c * v p := by
  have hterm : ∀ k : Fin (n + 1),
      Function.update f p (f p + c) k * v k = f k * v k + if k = p then c * v p else 0 := by
    intro k
    by_cases h : k = p
    · subst h; simp [add_mul]
    · simp [Function.update, h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ltr_loop_spec {d n : ℕ} (a α : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (i : Fin d) (inJi : Fin (n + 1) → Bool) (hinJi : ∀ j, inJi j = true ↔ j ∈ J i)
    (nxt : Fin (n + 1) → Fin (n + 1))
    (hnxt : ∀ j : Fin (n + 1), nxt j = ((J i).filter (j ≤ ·)).inf id)
    (k : ℕ) (hk : k ≤ n + 1)
    (lft0 : Fin (n + 1)) (α'0 : Fin d → Fin (n + 1) → ℝ)
    (hlft0 : ∀ hk0 : 1 ≤ k, lft0 = ((J i).filter (· ≤ ⟨k - 1, by omega⟩)).sup id)
    (hsupp0 : ∀ j : Fin (n + 1), j ∉ J i → α'0 i j = 0)
    (hpair0 : ∀ v : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), α'0 i j * v j =
        ∑ m : Fin k, α i ⟨m.val, by omega⟩ *
          (if ⟨m.val, by omega⟩ ∈ J i then v ⟨m.val, by omega⟩
           else
             let l := ((J i).filter (· ≤ ⟨m.val, by omega⟩)).sup id
             let r := ((J i).filter (⟨m.val, by omega⟩ ≤ ·)).inf id
             let γ := (a i ⟨m.val, by omega⟩ - a i l) / (a i r - a i l)
             (1 - γ) * v l + γ * v r))
    (t : ℕ) :
    let prog : StateM ℕ (Fin d → Fin (n + 1) → ℝ) := do
      let mut α' := α'0
      let mut lft := lft0
      for j in (List.finRange (n + 1)).drop k do
        LNTopology.Hermetization.tick 1
        if inJi j then
          lft := j
          let v ← radd (α' i j) (α i j)
          α' := Function.update α' i (Function.update (α' i) j v)
        else
          let r := nxt j
          let num ← rsub (a i j) (a i lft)
          let den ← rsub (a i r) (a i lft)
          let γ ← LNTopology.Hermetization.rdiv num den
          let γc ← rsub 1 γ
          let wl ← LNTopology.Hermetization.rmul γc (α i j)
          let vl ← radd (α' i lft) wl
          α' := Function.update α' i (Function.update (α' i) lft vl)
          let wr ← LNTopology.Hermetization.rmul γ (α i j)
          let vr ← radd (α' i r) wr
          α' := Function.update α' i (Function.update (α' i) r vr)
      return α'
    let res := prog.run t
    res.2 ≤ t + 9 * (n + 1 - k) ∧
    (∀ i', i' ≠ i → res.1 i' = α'0 i') ∧
    (∀ j : Fin (n + 1), j ∉ J i → res.1 i j = 0) ∧
    (∀ v : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), res.1 i j * v j =
        ∑ j : Fin (n + 1), α i j *
          (if j ∈ J i then v j
           else
             let l := ((J i).filter (· ≤ j)).sup id
             let r := ((J i).filter (j ≤ ·)).inf id
             let γ := (a i j - a i l) / (a i r - a i l)
             (1 - γ) * v l + γ * v r)) := by
  induction hrem : n + 1 - k generalizing k lft0 α'0 t with
  | zero =>
    have hkeq : k = n + 1 := by omega
    subst hkeq
    have hdrop : (List.finRange (n + 1)).drop (n + 1) = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]
    dsimp only
    rw [hdrop, sm_bind, sm_forIn_nil, sm_pure]
    refine ⟨by simp, fun _ _ => rfl, hsupp0, ?_⟩
    intro v; exact hpair0 v
  | succ rem ih =>
    have hk_lt : k < n + 1 := by omega
    have hdrop : (List.finRange (n + 1)).drop k =
        (⟨k, hk_lt⟩ : Fin (n + 1)) :: (List.finRange (n + 1)).drop (k + 1) := by
      have hk_len : k < (List.finRange (n + 1)).length := by simp; omega
      rw [List.drop_eq_getElem_cons hk_len]
      simp
    dsimp only
    rw [hdrop, sm_bind, sm_forIn_cons]
    simp only [sm_bind, sm_tick]
    set j : Fin (n + 1) := ⟨k, hk_lt⟩
    by_cases hj : j ∈ J i
    · rw [if_pos ((hinJi j).mpr hj)]
      simp only [sm_bind, sm_radd, sm_pure]
      set α'1 := Function.update α'0 i (Function.update (α'0 i) j (α'0 i j + α i j))
      have hlft1 : ∀ _ : 1 ≤ k + 1, j = ((J i).filter (· ≤ ⟨k + 1 - 1, by omega⟩)).sup id := by
        intro _
        have hj_eq : (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp [j])
        rw [hj_eq]
        apply le_antisymm
        · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hj, le_refl j⟩)
        · exact Finset.sup_le fun x hx => (Finset.mem_filter.mp hx).2
      have hsupp1 : ∀ j' : Fin (n + 1), j' ∉ J i → α'1 i j' = 0 := by
        intro j' hj'
        have hne : j' ≠ j := fun h => hj' (h ▸ hj)
        simp [α'1, Function.update, hne, hsupp0 j' hj']
      have hpair1 : ∀ v : Fin (n + 1) → ℝ,
          ∑ j' : Fin (n + 1), α'1 i j' * v j' =
            ∑ m : Fin (k + 1), α i ⟨m.val, by omega⟩ *
              (if ⟨m.val, by omega⟩ ∈ J i then v ⟨m.val, by omega⟩
               else
                 let l := ((J i).filter (· ≤ ⟨m.val, by omega⟩)).sup id
                 let r := ((J i).filter (⟨m.val, by omega⟩ ≤ ·)).inf id
                 let γ := (a i ⟨m.val, by omega⟩ - a i l) / (a i r - a i l)
                 (1 - γ) * v l + γ * v r) := by
        intro v
        conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [α'1, Function.update_self, sum_update_add, hpair0 v, Fin.val_castSucc, Fin.val_last]
        congr 1
        have hj_eq : (⟨k, by omega⟩ : Fin (n + 1)) = j := rfl
        rw [hj_eq, if_pos hj]
      have hsub := ih (k + 1) (by omega) j α'1 hlft1 hsupp1 hpair1 (t + 1 + 1) (by omega)
      dsimp only at hsub
      rw [sm_bind] at hsub
      simp only [sm_pure] at hsub ⊢
      refine ⟨by have := hsub.1; omega, ?_, hsub.2.2.1, hsub.2.2.2⟩
      intro i' hi'
      rw [hsub.2.1 i' hi']
      simp [α'1, hi']
    · have hfalse : inJi j = false := Bool.eq_false_iff.mpr (fun h => hj ((hinJi j).mp h))
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, sm_bind, sm_rsub, sm_rdiv, sm_rmul, sm_radd, sm_pure]
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        have : j = 0 := Fin.ext (by simp [j, this])
        exact hj (this ▸ (hJ i).1)
      have hlft_eq : lft0 = ((J i).filter (· ≤ j)).sup id := by
        rw [hlft0 hk_pos]
        congr 1; ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hle⟩
          refine ⟨hx, Fin.le_iff_val_le_val.mpr ?_⟩
          have : x.val ≤ k - 1 := hle
          dsimp [j]; omega
        · rintro ⟨hx, hle⟩
          refine ⟨hx, Fin.le_iff_val_le_val.mpr ?_⟩
          have hne : x ≠ j := fun h => hj (h ▸ hx)
          have hv : x.val ≠ k := fun h => hne (Fin.ext (by simpa [j] using h))
          have h1 : x.val ≤ k := hle
          simp; omega
      obtain ⟨hl_mem, _, _, hr_mem, _, _⟩ := bracket_props (J i) (hJ i).1 (hJ i).2 hj
      have hlft_mem : lft0 ∈ J i := hlft_eq ▸ hl_mem
      have hr_eq : nxt j = ((J i).filter (j ≤ ·)).inf id := hnxt j
      have hr_mem' : nxt j ∈ J i := hr_eq ▸ hr_mem
      set γ := (a i j - a i lft0) / (a i (nxt j) - a i lft0)
      set α'1 := Function.update α'0 i (Function.update (α'0 i) lft0 (α'0 i lft0 + (1 - γ) * α i j))
      set α'2 := Function.update α'1 i (Function.update (α'1 i) (nxt j) (α'1 i (nxt j) + γ * α i j))
      have hlft1 : ∀ _ : 1 ≤ k + 1, lft0 = ((J i).filter (· ≤ ⟨k + 1 - 1, by omega⟩)).sup id := by
        intro _
        have : (⟨k + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp [j])
        rw [this, hlft_eq]
      have hsupp2 : ∀ j' : Fin (n + 1), j' ∉ J i → α'2 i j' = 0 := by
        intro j' hj'
        have hne_r : j' ≠ nxt j := fun h => hj' (h ▸ hr_mem')
        have hne_l : j' ≠ lft0 := fun h => hj' (h ▸ hlft_mem)
        simp [α'2, α'1, Function.update, hne_r, hne_l, hsupp0 j' hj']
      have hpair2 : ∀ v : Fin (n + 1) → ℝ,
          ∑ j' : Fin (n + 1), α'2 i j' * v j' =
            ∑ m : Fin (k + 1), α i ⟨m.val, by omega⟩ *
              (if ⟨m.val, by omega⟩ ∈ J i then v ⟨m.val, by omega⟩
               else
                 let l := ((J i).filter (· ≤ ⟨m.val, by omega⟩)).sup id
                 let r := ((J i).filter (⟨m.val, by omega⟩ ≤ ·)).inf id
                 let γ' := (a i ⟨m.val, by omega⟩ - a i l) / (a i r - a i l)
                 (1 - γ') * v l + γ' * v r) := by
        intro v
        conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [α'2, α'1, Function.update_self, sum_update_add, hpair0 v, Fin.val_castSucc, Fin.val_last]
        have hj_eq : (⟨k, by omega⟩ : Fin (n + 1)) = j := rfl
        rw [hj_eq, if_neg hj, ← hlft_eq, ← hr_eq]
        dsimp only [γ]; ring
      have hsub := ih (k + 1) (by omega) lft0 α'2 hlft1 hsupp2 hpair2
        (t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega)
      dsimp only at hsub
      rw [sm_bind] at hsub
      simp only [sm_pure] at hsub ⊢
      refine ⟨by have := hsub.1; omega, ?_, hsub.2.2.1, hsub.2.2.2⟩
      intro i' hi'
      rw [hsub.2.1 i' hi']
      simp [α'2, α'1, hi']

private lemma spread_outer_loop_spec {d n : ℕ} (a α : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J)
    (inJ : Fin d → Fin (n + 1) → Bool) (hinJ : ∀ i j, inJ i j = true ↔ j ∈ J i)
    (is : List (Fin d)) (hnd : is.Nodup)
    (α'0 : Fin d → Fin (n + 1) → ℝ)
    (hzero0 : ∀ i ∈ is, ∀ j, α'0 i j = 0)
    (t : ℕ) :
    let prog : StateM ℕ (Fin d → Fin (n + 1) → ℝ) := do
      let mut α' := α'0
      for i in is do
        LNTopology.Hermetization.tick 1
        let mut nxt : Fin (n + 1) → Fin (n + 1) := fun _ => Fin.last n
        let mut cur : Fin (n + 1) := Fin.last n
        for jj in List.range (n + 1) do
          LNTopology.Hermetization.tick 1
          let j : Fin (n + 1) := ⟨n - jj, by omega⟩
          if inJ i j then cur := j
          nxt := Function.update nxt j cur
        let mut lft : Fin (n + 1) := 0
        for j in List.finRange (n + 1) do
          LNTopology.Hermetization.tick 1
          if inJ i j then
            lft := j
            let v ← radd (α' i j) (α i j)
            α' := Function.update α' i (Function.update (α' i) j v)
          else
            let r := nxt j
            let num ← rsub (a i j) (a i lft)
            let den ← rsub (a i r) (a i lft)
            let γ ← LNTopology.Hermetization.rdiv num den
            let γc ← rsub 1 γ
            let wl ← LNTopology.Hermetization.rmul γc (α i j)
            let vl ← radd (α' i lft) wl
            α' := Function.update α' i (Function.update (α' i) lft vl)
            let wr ← LNTopology.Hermetization.rmul γ (α i j)
            let vr ← radd (α' i r) wr
            α' := Function.update α' i (Function.update (α' i) r vr)
      return α'
    let res := prog.run t
    res.2 ≤ t + is.length * (1 + 10 * (n + 1)) ∧
    (∀ i, i ∉ is → res.1 i = α'0 i) ∧
    (∀ i ∈ is, ∀ j, j ∉ J i → res.1 i j = 0) ∧
    (∀ i ∈ is, ∀ v : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), res.1 i j * v j =
        ∑ j : Fin (n + 1), α i j * gammaJ a J (fun _ => v) i j) := by
  induction is generalizing α'0 t with
  | nil =>
    dsimp only
    rw [sm_bind, sm_forIn_nil, sm_pure]
    exact ⟨by simp, fun _ _ => rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons i is ih =>
    obtain ⟨hi_not_is, hnd_is⟩ := List.nodup_cons.mp hnd
    have hrtl := rtl_loop_spec (J i) (hJ i).2 (inJ i) (hinJ i) 0 (Nat.zero_le _)
      (fun _ => Fin.last n) (Fin.last n) (by simp) (fun j hj => by omega) (t + 1)
    have hdrop0_r : (List.range (n + 1)).drop 0 = List.range (n + 1) := List.drop_zero
    rw [hdrop0_r] at hrtl
    set p_r : StateM ℕ (Fin (n + 1) → Fin (n + 1)) := do
      let mut nxt : Fin (n + 1) → Fin (n + 1) := fun _ => Fin.last n
      let mut cur : Fin (n + 1) := Fin.last n
      for jj in List.range (n + 1) do
        LNTopology.Hermetization.tick 1
        let j : Fin (n + 1) := ⟨n - jj, by omega⟩
        if inJ i j then cur := j
        nxt := Function.update nxt j cur
      return nxt
    set res_r := p_r.run (t + 1)
    have hltr := ltr_loop_spec a α J hJ i (inJ i) (hinJ i) res_r.1 hrtl.2 0 (Nat.zero_le _)
      0 α'0 (fun h => by omega)
      (fun j _ => hzero0 i (List.mem_cons_self ..) j)
      (fun v => by simp [hzero0 i (List.mem_cons_self ..)]) res_r.2
    have hdrop0_l : (List.finRange (n + 1)).drop 0 = List.finRange (n + 1) := List.drop_zero
    rw [hdrop0_l] at hltr
    set p_l : StateM ℕ (Fin d → Fin (n + 1) → ℝ) := do
      let mut α' := α'0
      let mut lft : Fin (n + 1) := 0
      for j in List.finRange (n + 1) do
        LNTopology.Hermetization.tick 1
        if inJ i j then
          lft := j
          let v ← radd (α' i j) (α i j)
          α' := Function.update α' i (Function.update (α' i) j v)
        else
          let r := res_r.1 j
          let num ← rsub (a i j) (a i lft)
          let den ← rsub (a i r) (a i lft)
          let γ ← LNTopology.Hermetization.rdiv num den
          let γc ← rsub 1 γ
          let wl ← LNTopology.Hermetization.rmul γc (α i j)
          let vl ← radd (α' i lft) wl
          α' := Function.update α' i (Function.update (α' i) lft vl)
          let wr ← LNTopology.Hermetization.rmul γ (α i j)
          let vr ← radd (α' i r) wr
          α' := Function.update α' i (Function.update (α' i) r vr)
      return α'
    set res_l := p_l.run res_r.2
    have hzero1 : ∀ i' ∈ is, ∀ j, res_l.1 i' j = 0 := by
      intro i' hi' j
      have hne : i' ≠ i := fun h => hi_not_is (h ▸ hi')
      rw [hltr.2.1 i' hne]
      exact hzero0 i' (List.mem_cons_of_mem i hi') j
    have hsub := ih hnd_is res_l.1 hzero1 res_l.2
    have hstep_run : (do
        let mut α' := α'0
        for i' in i :: is do
          LNTopology.Hermetization.tick 1
          let mut nxt : Fin (n + 1) → Fin (n + 1) := fun _ => Fin.last n
          let mut cur : Fin (n + 1) := Fin.last n
          for jj in List.range (n + 1) do
            LNTopology.Hermetization.tick 1
            let j : Fin (n + 1) := ⟨n - jj, by omega⟩
            if inJ i' j then cur := j
            nxt := Function.update nxt j cur
          let mut lft : Fin (n + 1) := 0
          for j in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            if inJ i' j then
              lft := j
              let v ← radd (α' i' j) (α i' j)
              α' := Function.update α' i' (Function.update (α' i') j v)
            else
              let r := nxt j
              let num ← rsub (a i' j) (a i' lft)
              let den ← rsub (a i' r) (a i' lft)
              let γ ← LNTopology.Hermetization.rdiv num den
              let γc ← rsub 1 γ
              let wl ← LNTopology.Hermetization.rmul γc (α i' j)
              let vl ← radd (α' i' lft) wl
              α' := Function.update α' i' (Function.update (α' i') lft vl)
              let wr ← LNTopology.Hermetization.rmul γ (α i' j)
              let vr ← radd (α' i' r) wr
              α' := Function.update α' i' (Function.update (α' i') r vr)
        return α').run t =
      (do
        let mut α' := res_l.1
        for i' in is do
          LNTopology.Hermetization.tick 1
          let mut nxt : Fin (n + 1) → Fin (n + 1) := fun _ => Fin.last n
          let mut cur : Fin (n + 1) := Fin.last n
          for jj in List.range (n + 1) do
            LNTopology.Hermetization.tick 1
            let j : Fin (n + 1) := ⟨n - jj, by omega⟩
            if inJ i' j then cur := j
            nxt := Function.update nxt j cur
          let mut lft : Fin (n + 1) := 0
          for j in List.finRange (n + 1) do
            LNTopology.Hermetization.tick 1
            if inJ i' j then
              lft := j
              let v ← radd (α' i' j) (α i' j)
              α' := Function.update α' i' (Function.update (α' i') j v)
            else
              let r := nxt j
              let num ← rsub (a i' j) (a i' lft)
              let den ← rsub (a i' r) (a i' lft)
              let γ ← LNTopology.Hermetization.rdiv num den
              let γc ← rsub 1 γ
              let wl ← LNTopology.Hermetization.rmul γc (α i' j)
              let vl ← radd (α' i' lft) wl
              α' := Function.update α' i' (Function.update (α' i') lft vl)
              let wr ← LNTopology.Hermetization.rmul γ (α i' j)
              let vr ← radd (α' i' r) wr
              α' := Function.update α' i' (Function.update (α' i') r vr)
        return α').run res_l.2 := by
      rw [sm_bind, sm_forIn_cons, sm_bind, sm_tick]
      dsimp only [res_r, p_r, res_l, p_l]
      simp only [sm_bind, sm_pure]
    dsimp only at hsub ⊢
    rw [hstep_run]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have ht_r : res_r.2 = t + 1 + (n + 1) := by simpa using hrtl.1
      have ht_l : res_l.2 ≤ res_r.2 + 9 * (n + 1) := by simpa using hltr.1
      have ht_sub := hsub.1
      simp only [List.length_cons]; nlinarith
    · intro i' hi'
      have hne : i' ≠ i := fun h => hi' (h ▸ List.mem_cons_self ..)
      have hnot_is : i' ∉ is := fun h => hi' (List.mem_cons_of_mem i h)
      rw [hsub.2.1 i' hnot_is, hltr.2.1 i' hne]
    · intro i' hi' j hj
      rcases List.mem_cons.mp hi' with rfl | hi'_is
      · rw [hsub.2.1 i' hi_not_is]; exact hltr.2.2.1 j hj
      · exact hsub.2.2.1 i' hi'_is j hj
    · intro i' hi' v
      rcases List.mem_cons.mp hi' with rfl | hi'_is
      · rw [hsub.2.1 i' hi_not_is]
        exact hltr.2.2.2 v
      · exact hsub.2.2.2 i' hi'_is v

private lemma facetGen_spec {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (u : Fin d → Fin (n + 1) → ℝ)
    (hlift_val : ((liftProg a u).run 0).1 = liftS a u) :
    let s := liftS a u
    let J := Jof a u
    let out := ((alg1Prog a φ s).run 0).1
    let res := (facetGen a φ u).run 0
    res.1.2 = out.2 ∧
    (∀ i j, j ∉ J i → res.1.1 i j = 0) ∧
    (∀ v : Fin d → Fin (n + 1) → ℝ, ip res.1.1 v = ip out.1 (gammaJ a J v)) ∧
    res.2 ≤ ((liftProg a u).run 0).2 + ((alg1Prog a φ s).run 0).2 + 30 * d * n := by
  intro s J out
  have hJ : IsJTuple J := isJTuple_Jof ha u
  let inJProg : (Fin d → Fin (n + 1) → ℝ) → StateM ℕ (Fin d → Fin (n + 1) → Bool) :=
    fun s' =>
      forIn (List.finRange d) (fun _ _ => false) fun (i : Fin d) (b : Fin d → Fin (n + 1) → Bool) => do
        LNTopology.Hermetization.tick 1
        let b ← forIn (List.finRange (n + 1)) b fun (j : Fin (n + 1)) (b : Fin d → Fin (n + 1) → Bool) => do
          LNTopology.Hermetization.tick 1
          let e ← LNTopology.Hermetization.req (u i j) (s' i j)
          pure (ForInStep.yield (Function.update b i (Function.update (b i) j e)))
        pure (ForInStep.yield b)
  let spreadProg : (Fin d → Fin (n + 1) → Bool) → (Fin d → Fin (n + 1) → ℝ) →
      StateM ℕ (Fin d → Fin (n + 1) → ℝ) := fun inJ α => do
    let mut α' : Fin d → Fin (n + 1) → ℝ := fun _ _ => 0
    for i in List.finRange d do
      LNTopology.Hermetization.tick 1
      let mut nxt : Fin (n + 1) → Fin (n + 1) := fun _ => Fin.last n
      let mut cur : Fin (n + 1) := Fin.last n
      for jj in List.range (n + 1) do
        LNTopology.Hermetization.tick 1
        let j : Fin (n + 1) := ⟨n - jj, by omega⟩
        if inJ i j then cur := j
        nxt := Function.update nxt j cur
      let mut lft : Fin (n + 1) := 0
      for j in List.finRange (n + 1) do
        LNTopology.Hermetization.tick 1
        if inJ i j then
          lft := j
          let v ← radd (α' i j) (α i j)
          α' := Function.update α' i (Function.update (α' i) j v)
        else
          let r := nxt j
          let num ← rsub (a i j) (a i lft)
          let den ← rsub (a i r) (a i lft)
          let γ ← LNTopology.Hermetization.rdiv num den
          let γc ← rsub 1 γ
          let wl ← LNTopology.Hermetization.rmul γc (α i j)
          let vl ← radd (α' i lft) wl
          α' := Function.update α' i (Function.update (α' i) lft vl)
          let wr ← LNTopology.Hermetization.rmul γ (α i j)
          let vr ← radd (α' i r) wr
          α' := Function.update α' i (Function.update (α' i) r vr)
    return α'
  have hfg_eq : facetGen a φ u = (do
      let s' ← liftProg a u
      let inJ ← inJProg s'
      let out' ← alg1Prog a φ s'
      let α' ← spreadProg inJ out'.1
      pure (α', out'.2)) := rfl
  set r1 := (liftProg a u).run 0
  set r2 := (inJProg s).run r1.2
  have hr2_spec := inJ_outer_loop_spec u s (List.finRange d) (fun _ _ => false) r1.2
  have hinJ_iff : ∀ i j, r2.1 i j = true ↔ j ∈ J i := by
    intro i j
    rw [hr2_spec.2 i j, if_pos (List.mem_finRange i)]
    simp only [decide_eq_true_eq, J, Jof, Finset.mem_filter, Finset.mem_univ, true_and, s]
  set r3 := (alg1Prog a φ s).run r2.2
  have hr3_shift : r3 = (out, r2.2 + ((alg1Prog a φ s).run 0).2) :=
    tickShift_alg1Prog a φ s r2.2
  set r4 := (spreadProg r2.1 out.1).run (r2.2 + ((alg1Prog a φ s).run 0).2)
  have hr4_spec := spread_outer_loop_spec a out.1 J hJ r2.1 hinJ_iff (List.finRange d)
    (List.nodup_finRange d) (fun _ _ => 0) (fun _ _ _ => rfl) (r2.2 + ((alg1Prog a φ s).run 0).2)
  have hrun : (facetGen a φ u).run 0 = ((r4.1, out.2), r4.2) := by
    rw [hfg_eq, sm_bind]
    change (do
      let inJ ← inJProg r1.1
      let out' ← alg1Prog a φ r1.1
      let α' ← spreadProg inJ out'.1
      pure (α', out'.2)).run r1.2 = _
    rw [show r1.1 = s from hlift_val, sm_bind]
    change (do
      let out' ← alg1Prog a φ s
      let α' ← spreadProg r2.1 out'.1
      pure (α', out'.2)).run r2.2 = _
    rw [sm_bind]
    change (do
      let α' ← spreadProg r2.1 r3.1.1
      pure (α', r3.1.2)).run r3.2 = _
    rw [hr3_shift]; dsimp only
    rw [sm_bind, sm_pure]
  rw [hrun]; dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j hj; exact hr4_spec.2.2.1 i (List.mem_finRange i) j hj
  · intro v
    unfold ip
    apply Finset.sum_congr rfl; intro i _
    have hrow := hr4_spec.2.2.2 i (List.mem_finRange i) (v i)
    rw [hrow]
    apply Finset.sum_congr rfl; intro j _
    rfl
  · simp only [List.length_finRange] at hr2_spec hr4_spec
    have ht2 : r2.2 = r1.2 + d * (1 + 2 * (n + 1)) := hr2_spec.1
    have ht4 : r4.2 ≤ r2.2 + ((alg1Prog a φ s).run 0).2 + d * (1 + 10 * (n + 1)) := hr4_spec.1
    have hd_le_dn : d ≤ d * n := Nat.le_mul_of_pos_right d hn
    nlinarith

end Thm2Helpers

open Thm2Helpers in
theorem solution :
    ∃ C : ℕ, ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ a : Fin d → Fin (n + 1) → ℝ, (∀ i, StrictMono (a i)) →
      ∀ φ : (Fin d → ℝ) → ℝ, Continuous φ →
      ConcaveExtendable (Q a) (vertQ a) (phiBar φ) →
      Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a) →
      ∀ u ∈ P a,
        ((facetGen a φ u).run 0).2 ≤ C * d * n * (Nat.log 2 d + 1) ∧
        IsTightFacet (P a) (concOn (P a) (phiBar φ))
          (fun u' => ip ((facetGen a φ u).run 0).1.1 u' + ((facetGen a φ u).run 0).1.2) u := by
  obtain ⟨C_lift, hP2⟩ := proposition_2
  obtain ⟨C_alg1, hC1⟩ := corollary_1
  refine ⟨C_lift + C_alg1 + 30, fun d n hd hn a ha φ hφ hext hsup u hu => ?_⟩
  have hpoly : IsPolyhedralOn (Q a) (concOn (Q a) (phiBar φ)) :=
    concOn_Q_isPolyhedral hd hn a ha φ hφ hext hsup
  obtain ⟨hlift_t, hlift_val, hs_FJ, hs_QJ, hlift_facet⟩ := hP2 d n hd hn a ha φ hφ hpoly u hu
  set s := liftS a u
  set J := Jof a u
  have hJ : IsJTuple J := isJTuple_Jof ha u
  have hs_Q : s ∈ Q a := by
    intro i
    exact convexHull_mono (Set.image_subset_range (vtx a i) (J i : Set (Fin (n + 1)))) (hs_FJ i)
  have halg1_t : ((alg1Prog a φ s).run 0).2 ≤ C_alg1 * d * n * (Nat.log 2 d + 1) :=
    (hC1 d n hd hn a ha φ hφ hext hsup s hs_Q).1
  have hcor2 := (corollary_2 hd hn a ha φ hφ J hJ s hs_FJ hsup hext).1
  have hfg := facetGen_spec hd hn a ha φ u hlift_val
  rcases hfg with ⟨hb_eq, hsupp, hip_eq, hticks⟩
  set α' := ((facetGen a φ u).run 0).1.1
  set b := ((facetGen a φ u).run 0).1.2
  set α := ((alg1Prog a φ s).run 0).1.1
  refine ⟨?_, ?_⟩
  · have hdn_le : d * n ≤ d * n * (Nat.log 2 d + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hlift_t' : ((liftProg a u).run 0).2 ≤ C_lift * d * n * (Nat.log 2 d + 1) := by
      calc ((liftProg a u).run 0).2 ≤ C_lift * d * n := hlift_t
        _ = C_lift * (d * n) := by ring
        _ ≤ C_lift * (d * n * (Nat.log 2 d + 1)) := Nat.mul_le_mul_left C_lift hdn_le
        _ = C_lift * d * n * (Nat.log 2 d + 1) := by ring
    have h30 : 30 * d * n ≤ 30 * d * n * (Nat.log 2 d + 1) := by
      calc 30 * d * n = 30 * (d * n) := by ring
        _ ≤ 30 * (d * n * (Nat.log 2 d + 1)) := Nat.mul_le_mul_left 30 hdn_le
        _ = 30 * d * n * (Nat.log 2 d + 1) := by ring
    calc ((facetGen a φ u).run 0).2
        ≤ ((liftProg a u).run 0).2 + ((alg1Prog a φ s).run 0).2 + 30 * d * n := hticks
      _ ≤ C_lift * d * n * (Nat.log 2 d + 1) + C_alg1 * d * n * (Nat.log 2 d + 1) +
            30 * d * n * (Nat.log 2 d + 1) := by omega
      _ = (C_lift + C_alg1 + 30) * d * n * (Nat.log 2 d + 1) := by ring
  · have hpad_eq : padJ J (restrictJ J α') = α' := by
      funext i j
      unfold padJ restrictJ
      by_cases hj : j ∈ J i
      · simp [hj]
      · simp [hj, hsupp i j hj]
    rw [← hpad_eq]
    apply hlift_facet (restrictJ J α') b
    have hlem3 := (lemma_3 hd hn a ha φ hφ hpoly J hJ).1
    have hconc_eq : ∀ y ∈ QJ a J,
        concOn (QJ a J) (phiBarJ φ J) y = concOn (FJ a J) (phiBar φ) (AmapJ a J y) := by
      intro y hy
      have h1 := hlem3 (AmapJ a J y) (AmapJ_mem_FJ ha hJ hy)
      rw [restrictJ_AmapJ] at h1
      exact h1.symm
    have hip_QJ : ∀ y : (i : Fin d) → J i → ℝ,
        ip (restrictJ J α') y + b = ip α (AmapJ a J y) + ((alg1Prog a φ s).run 0).1.2 := by
      intro y
      rw [hb_eq]
      congr 1
      have hpad_ip : ip (restrictJ J α') y = ip α' (padJ J y) := by
        unfold ip restrictJ padJ
        apply Finset.sum_congr rfl; intro i _
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (J i))]
        · rw [← Finset.sum_attach (J i)]
          apply Finset.sum_congr rfl; intro j _
          simp [j.2]
        · intro j _ hj; simp [hj]
      rw [hpad_ip, hip_eq (padJ J y)]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      dsimp only
      rw [hconc_eq y hy, hip_QJ y]
      exact hcor2.1 (AmapJ a J y) (AmapJ_mem_FJ ha hJ hy)
    · refine ⟨hs_QJ, ?_⟩
      dsimp only
      rw [hconc_eq (restrictJ J s) hs_QJ, hip_QJ (restrictJ J s), AmapJ_restrictJ_eq ha hJ hs_FJ]
      exact hcor2.2.1.2
    · set T_QJ := {y ∈ QJ a J | concOn (QJ a J) (phiBarJ φ J) y = ip (restrictJ J α') y + b}
      set T_FJ := {s' ∈ FJ a J | concOn (FJ a J) (phiBar φ) s' = ip α s' + ((alg1Prog a φ s).run 0).1.2}
      have hT_img : (amapLin a J) '' T_QJ = T_FJ := by
        ext s'; constructor
        · rintro ⟨y, ⟨hy_QJ, hy_eq⟩, rfl⟩
          change AmapJ a J y ∈ T_FJ
          refine ⟨AmapJ_mem_FJ ha hJ hy_QJ, ?_⟩
          rw [← hconc_eq y hy_QJ, ← hip_QJ y]; exact hy_eq
        · rintro ⟨hs'_FJ, hs'_eq⟩
          refine ⟨restrictJ J s', ⟨restrictJ_mem_QJ a J hs'_FJ, ?_⟩, AmapJ_restrictJ_eq ha hJ hs'_FJ⟩
          rw [hconc_eq _ (restrictJ_mem_QJ a J hs'_FJ), hip_QJ _, AmapJ_restrictJ_eq ha hJ hs'_FJ]
          exact hs'_eq
      have hQ_img : (amapLin a J) '' QJ a J = FJ a J := AmapJ_image_QJ ha hJ
      have hdim_T := finrank_vectorSpan_image_inj (amapLin a J) (amapLin_injective a J) T_QJ
      have hdim_Q := finrank_vectorSpan_image_inj (amapLin a J) (amapLin_injective a J) (QJ a J)
      rw [hT_img] at hdim_T
      rw [hQ_img] at hdim_Q
      rw [← hdim_T, ← hdim_Q]
      exact hcor2.2.2
