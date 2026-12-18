-- Prove2me | Definitions.hex_20.hex_63.Def_OptCorrEqEFG_T5K_LPB
-- name    : OptCorrEqEFG_T5K_LPB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:25:28.005826+00:00
-- url     : https://prove2.me/theorems/20637819-6c63-50d0-a50c-acf36cd4e1ed
-- title:
--   Theorem 5 proof library: box bound and projection
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the box bound on a bounded rational polytope (Farkas), existence of the Euclidean projection, its KKT multipliers with explicit bounds, and the projection theorem for multiplier players.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_99.hex_73.Def_OptCorrEqEFG_T5K_LPA
import Theorems.hex_ab.hex_e8.Thm_LinearOptimization_farkas_inequality_form_fintype
import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
section PK_Sol5_LPH_Box
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open FixpReciprocal Matrix
theorem mem_dom_iff (d : BasicData) (x : Fin d.circ.n → ℝ) :
    x ∈ d.dom ↔ ∀ r < mR d, ∑ i : Fin d.circ.n, (aE d r i : ℝ) * x i ≤ (bE d r : ℝ) := by
  constructor
  · intro hx r hr
    have hmem : d.rows[r] ∈ d.rows := List.getElem_mem hr
    have := hx _ hmem
    simpa [aE, bE, List.getElem?_eq_getElem hr] using this
  · intro h row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
    have := h r hr
    simpa [aE, bE, List.getElem?_eq_getElem hr] using this
theorem farkas_T (d : BasicData) (T : Finset ℕ) (β : ℕ → ℝ) (c : Fin d.circ.n → ℝ) (D : ℝ)
    (hfeas : ∃ x : Fin d.circ.n → ℝ, ∀ r ∈ T, ∑ i : Fin d.circ.n, (aE d r i : ℝ) * x i ≤ β r)
    (himp : ∀ x : Fin d.circ.n → ℝ, (∀ r ∈ T, ∑ i : Fin d.circ.n, (aE d r i : ℝ) * x i ≤ β r) →
      ∑ i, c i * x i ≤ D) :
    ∃ lam0 : ℕ → ℝ, (∀ r ∈ T, 0 ≤ lam0 r) ∧
      ∀ j : Fin d.circ.n, ∑ r ∈ T, lam0 r * (aE d r j : ℝ) = c j := by
  classical
  let A : Matrix ↥T (Fin d.circ.n) ℝ := fun r i => (aE d r.1 i : ℝ)
  have hA : ∀ x : Fin d.circ.n → ℝ, A.mulVec x ≤ (fun r => β r.1) ↔
      ∀ r ∈ T, ∑ i : Fin d.circ.n, (aE d r i : ℝ) * x i ≤ β r := by
    intro x
    constructor
    · intro h r hr
      have := h ⟨r, hr⟩
      simpa [A, mulVec, dotProduct] using this
    · intro h r
      have := h r.1 r.2
      simpa [A, mulVec, dotProduct] using this
  have hfe : ∃ x : Fin d.circ.n → ℝ, A.mulVec x ≤ (fun r => β r.1) := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨x, (hA x).mpr hx⟩
  obtain ⟨p, hp0, hpc, -⟩ :=
    (LinearOptimization.farkas_inequality_form_fintype A (fun r => β r.1) c D hfe).mp
      (fun x hx => by
        have := himp x ((hA x).mp hx)
        simpa [dotProduct] using this)
  refine ⟨fun r => if h : r ∈ T then p ⟨r, h⟩ else 0, ?_, ?_⟩
  · intro r hr
    simp only [dif_pos hr]
    exact hp0 ⟨r, hr⟩
  · intro j
    have := congrFun hpc j
    simp only [mulVec, dotProduct] at this
    rw [← this, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [dif_pos r.2]
    rw [mul_comm]; rfl
theorem exp_box (L : ℕ) (hL : 1 ≤ L) : 12 * L ^ 3 + 2 * L ≤ 16 * L ^ 4 := by
  have h1 : L ≤ L ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by norm_num)
  omega
theorem exp_lam (L : ℕ) (hL : 1 ≤ L) : 12 * L ^ 3 + (16 * L ^ 4 + 1) ≤ 64 * L ^ 6 := by
  have h0 : 1 ≤ L ^ 6 := Nat.one_le_pow _ _ hL
  have h3 : L ^ 3 ≤ L ^ 6 := Nat.pow_le_pow_right hL (by norm_num)
  have h4 : L ^ 4 ≤ L ^ 6 := Nat.pow_le_pow_right hL (by norm_num)
  omega
theorem small_real (L : ℕ) (q : ℚ) (h : q.num.natAbs < 2 ^ L) : |(q : ℝ)| ≤ 2 ^ L :=
  (abs_le_natAbs q).trans (by exact_mod_cast h.le)
theorem Bq_cast (d : BasicData) : ((Bq d : ℚ) : ℝ) = 2 ^ (16 * Lsz d ^ 4) := by
  simp [Bq, bexp]
theorem Lam_cast (d : BasicData) : ((Lam d : ℚ) : ℝ) = 2 ^ (64 * Lsz d ^ 6) := by
  simp [Lam, lexp]
theorem entry_le_Bq (d : BasicData) (q : ℚ) (h : q.num.natAbs < 2 ^ Lsz d) : |q| ≤ Bq d := by
  have h1 := small_real (Lsz d) q h
  have h2 : (2 : ℝ) ^ Lsz d ≤ 2 ^ (16 * Lsz d ^ 4) := by
    have := exp_box (Lsz d) (one_le_Lsz d)
    exact pow_le_pow_right₀ (by norm_num) (by
      have : Lsz d ≤ 2 * Lsz d := by omega
      omega)
  have h3 : ((|q| : ℚ) : ℝ) ≤ ((Bq d : ℚ) : ℝ) := by
    rw [Bq_cast, Rat.cast_abs]; exact h1.trans h2
  exact_mod_cast h3
theorem lin_bound (I : BasicInst) (c : Fin I.1.circ.n → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (x : Fin I.1.circ.n → ℝ) (hx : x ∈ I.1.dom) :
    ∑ i, c i * x i ≤ (mR I.1 : ℝ) * (2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1) := by
  classical
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp I.2.bounded
  have hRx : ∀ z ∈ I.1.dom, ∀ i, |z i| ≤ R := fun z hz i =>
    (norm_le_pi_norm z i).trans (hR z hz)
  obtain ⟨lam0, h0, hg⟩ := farkas_T I.1 (Finset.range (mR I.1)) (fun r => (bE I.1 r : ℝ)) c
    (I.1.circ.n * R)
    (by
      obtain ⟨z, hz⟩ := I.2.nonempty
      exact ⟨z, fun r hr => (mem_dom_iff I.1 z).mp hz r (Finset.mem_range.mp hr)⟩)
    (by
      intro z hz
      have hz' : z ∈ I.1.dom := (mem_dom_iff I.1 z).mpr fun r hr => hz r (Finset.mem_range.mpr hr)
      calc ∑ i, c i * z i ≤ ∑ i, |c i * z i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin I.1.circ.n, R := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            calc |c i| * |z i| ≤ 1 * R :=
                  mul_le_mul (hc i) (hRx z hz' i) (abs_nonneg _) (by norm_num)
              _ = R := one_mul R
        _ = I.1.circ.n * R := by simp)
  obtain ⟨lam, hl0, -, hlg, hlb⟩ := rep I (Finset.range (mR I.1)) c lam0 h0 hg 1 (by norm_num) hc
  have hxr := (mem_dom_iff I.1 x).mp hx
  calc ∑ i, c i * x i = ∑ i : Fin I.1.circ.n, (∑ r ∈ Finset.range (mR I.1), lam r * (aE I.1 r i : ℝ)) * x i := by
        simp only [hlg]
    _ = ∑ r ∈ Finset.range (mR I.1), lam r * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * x i := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ r ∈ Finset.range (mR I.1), lam r * (bE I.1 r : ℝ) :=
        Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left (hxr r (Finset.mem_range.mp hr)) (hl0 r)
    _ ≤ ∑ _r ∈ Finset.range (mR I.1), 2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hb : (bE I.1 r : ℝ) ≤ 2 ^ Lsz I.1 :=
          (le_abs_self _).trans (small_real _ _ (bE_small I.1 r).1)
        have := hlb r
        calc lam r * (bE I.1 r : ℝ) ≤ lam r * 2 ^ Lsz I.1 :=
              mul_le_mul_of_nonneg_left hb (hl0 r)
          _ ≤ 2 ^ (12 * Lsz I.1 ^ 3) * 1 * 2 ^ Lsz I.1 :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1 := by ring
    _ = (mR I.1 : ℝ) * (2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1) := by simp
theorem coord_bound (I : BasicInst) (x : Fin I.1.circ.n → ℝ) (hx : x ∈ I.1.dom)
    (j : Fin I.1.circ.n) : |x j| ≤ (Bq I.1 : ℝ) := by
  classical
  have hm : (mR I.1 : ℝ) ≤ 2 ^ Lsz I.1 := by
    have := mR_le I.1
    exact_mod_cast (this.trans (Nat.lt_two_pow_self).le)
  have hK : (mR I.1 : ℝ) * (2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1) ≤ (Bq I.1 : ℝ) := by
    rw [Bq_cast]
    calc (mR I.1 : ℝ) * (2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1)
        ≤ 2 ^ Lsz I.1 * (2 ^ (12 * Lsz I.1 ^ 3) * 2 ^ Lsz I.1) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 2 ^ (12 * Lsz I.1 ^ 3 + 2 * Lsz I.1) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (16 * Lsz I.1 ^ 4) :=
          pow_le_pow_right₀ (by norm_num) (exp_box _ (one_le_Lsz I.1))
  have hp := lin_bound I (Pi.single j 1) (fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]) x hx
  have hn := lin_bound I (Pi.single j (-1)) (fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]) x hx
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, neg_one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hp hn
  rw [abs_le]
  constructor <;> linarith
theorem box_bound' (I : BasicInst) : (∀ x ∈ I.1.dom, ∀ j, |x j| ≤ (Bq I.1 : ℝ)) ∧
    (∀ r j, |aE I.1 r j| ≤ Bq I.1) ∧ (∀ r, |bE I.1 r| ≤ Bq I.1) :=
  ⟨fun x hx j => coord_bound I x hx j, fun r j => entry_le_Bq I.1 _ (aE_small I.1 r j).1,
    fun r => entry_le_Bq I.1 _ (bE_small I.1 r).1⟩
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Box

section PK_Sol5_LPH_Proj
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open FixpReciprocal Filter Topology
theorem exists_proj (I : BasicInst) (x : Fin I.1.circ.n → ℝ) :
    ∃ ys ∈ I.1.dom, ∀ z ∈ I.1.dom,
      ∑ j, (x j - ys j) ^ 2 ≤ ∑ j, (x j - z j) ^ 2 := by
  have hcl : IsClosed I.1.dom := by
    have : I.1.dom = ⋂ r ∈ Finset.range (mR I.1),
        {z : Fin I.1.circ.n → ℝ | ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * z i ≤ bE I.1 r} := by
      ext z; simp [mem_dom_iff]
    rw [this]
    exact isClosed_biInter fun r _ => isClosed_le (by fun_prop) continuous_const
  have hc : IsCompact I.1.dom := Metric.isCompact_of_isClosed_isBounded hcl I.2.bounded
  obtain ⟨ys, hys, hmin⟩ := hc.exists_isMinOn I.2.nonempty
    (f := fun z : Fin I.1.circ.n → ℝ => ∑ j, (x j - z j) ^ 2) (by fun_prop)
  exact ⟨ys, hys, fun z hz => isMinOn_iff.mp hmin z hz⟩
theorem var_ineq (I : BasicInst) (x ys : Fin I.1.circ.n → ℝ) (hys : ys ∈ I.1.dom)
    (hmin : ∀ z ∈ I.1.dom, ∑ j, (x j - ys j) ^ 2 ≤ ∑ j, (x j - z j) ^ 2)
    (dv : Fin I.1.circ.n → ℝ)
    (hdv : ∀ r < mR I.1, ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i = bE I.1 r →
      ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i ≤ 0) :
    ∑ i, (x i - ys i) * dv i ≤ 0 := by
  by_contra hS
  push Not at hS
  set S0 := ∑ i, (x i - ys i) * dv i with hS0
  set N := ∑ i, dv i ^ 2 with hN
  have hysr := (mem_dom_iff I.1 ys).mp hys
  have ha : ∀ r ∈ Finset.range (mR I.1), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i < bE I.1 r →
        ε * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i <
          bE I.1 r - ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i) := by
    intro r _
    by_cases hlt : ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i < bE I.1 r
    · have hpos : (0 : ℝ) < bE I.1 r - ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i := by
        linarith
      have ht : Tendsto (fun ε : ℝ => ε * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i)
          (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => ε * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i)
            (𝓝 0) (𝓝 (0 * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually (gt_mem_nhds hpos)).mono fun ε hε _ => hε
    · exact Eventually.of_forall fun ε h => absurd h hlt
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * N < 2 * S0 := by
    have ht : Tendsto (fun ε : ℝ => ε * N) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε * N) (𝓝 0) (𝓝 (0 * N)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds (by linarith))
  have hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  obtain ⟨ε, hεa, hεb, hεc⟩ :=
    (((Filter.eventually_all_finset _).mpr ha).and (hb.and hc)).exists
  set z : Fin I.1.circ.n → ℝ := fun i => ys i + ε * dv i with hz
  have hzD : z ∈ I.1.dom := by
    rw [mem_dom_iff]
    intro r hr
    have hsplit : ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * z i =
        ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i +
          ε * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i := by
      simp only [hz, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    by_cases heq : ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i = bE I.1 r
    · have := hdv r hr heq
      have : ε * ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * dv i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hεc.le this
      linarith
    · have hlt : ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i < bE I.1 r :=
        lt_of_le_of_ne (hysr r hr) heq
      have := hεa r (Finset.mem_range.mpr hr) hlt
      linarith
  have hfz : ∑ j, (x j - z j) ^ 2 = ∑ j, (x j - ys j) ^ 2 - ε * (2 * S0 - ε * N) := by
    calc ∑ j, (x j - z j) ^ 2
        = ∑ j, ((x j - ys j) ^ 2 - ε * (2 * ((x j - ys j) * dv j) - ε * dv j ^ 2)) :=
          Finset.sum_congr rfl fun j _ => by simp only [hz]; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  have := hmin z hzD
  have hpos : 0 < ε * (2 * S0 - ε * N) := mul_pos hεc (by linarith)
  linarith
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Proj

section PK_Sol5_LPH_Proj2
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open FixpReciprocal
theorem kkt (I : BasicInst) (x : Fin I.1.circ.n → ℝ) (hx : ∀ j, |x j| ≤ (Bq I.1 : ℝ)) :
    ∃ ys ∈ I.1.dom, (∀ z ∈ I.1.dom, ∑ j, (x j - ys j) ^ 2 ≤ ∑ j, (x j - z j) ^ 2) ∧
      ∃ lam : ℕ → ℝ, (∀ r, 0 ≤ lam r) ∧
        (∀ r, lam r ≠ 0 → r < mR I.1 ∧
          ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i = bE I.1 r) ∧
        (∀ j : Fin I.1.circ.n,
          ∑ r ∈ Finset.range (mR I.1), lam r * (aE I.1 r j : ℝ) = x j - ys j) ∧
        ∀ r, lam r ≤ (Lam I.1 : ℝ) := by
  classical
  obtain ⟨ys, hys, hmin⟩ := exists_proj I x
  let T := (Finset.range (mR I.1)).filter
    (fun r => ∑ i : Fin I.1.circ.n, (aE I.1 r i : ℝ) * ys i = bE I.1 r)
  obtain ⟨lam0, h0, hg⟩ := farkas_T I.1 T (fun _ => 0) (fun j => x j - ys j) 0
    ⟨0, fun r _ => by simp⟩
    (fun dv hdv => var_ineq I x ys hys hmin dv fun r hr heq =>
      hdv r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, heq⟩))
  have hV : ∀ j, |x j - ys j| ≤ 2 * (Bq I.1 : ℝ) := by
    intro j
    have h1 := hx j
    have h2 := coord_bound I ys hys j
    calc |x j - ys j| ≤ |x j| + |ys j| := abs_sub _ _
      _ ≤ 2 * (Bq I.1 : ℝ) := by linarith
  have hB0 : (0 : ℝ) ≤ 2 * (Bq I.1 : ℝ) := by rw [Bq_cast]; positivity
  obtain ⟨lam, hl0, hlT, hlg, hlb⟩ := rep I T (fun j => x j - ys j) lam0 h0 hg _ hB0 hV
  refine ⟨ys, hys, hmin, lam, hl0, ?_, ?_, ?_⟩
  · intro r hr
    by_contra hc
    have hrT : r ∈ T := by
      by_contra hn; exact hr (hlT r hn)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hrT
    exact hc ⟨Finset.mem_range.mp h1, h2⟩
  · intro j
    rw [← hlg j]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    rw [hlT r hr, zero_mul]
  · intro r
    refine (hlb r).trans ?_
    rw [Bq_cast, Lam_cast]
    have hL := exp_lam (Lsz I.1) (one_le_Lsz I.1)
    calc (2 : ℝ) ^ (12 * Lsz I.1 ^ 3) * (2 * 2 ^ (16 * Lsz I.1 ^ 4))
        = 2 ^ (12 * Lsz I.1 ^ 3 + (16 * Lsz I.1 ^ 4 + 1)) := by
          rw [pow_add, pow_succ]; ring
      _ ≤ 2 ^ (64 * Lsz I.1 ^ 6) := pow_le_pow_right₀ (by norm_num) hL
theorem proj_core (I : BasicInst) (x : Fin I.1.circ.n → ℝ) (hx : ∀ j, |x j| ≤ (Bq I.1 : ℝ))
    (p : ℕ → ℝ) (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1) (y : Fin I.1.circ.n → ℝ)
    (hy : ∀ j, y j = x j - (Lam I.1 : ℝ) *
      ∑ r' ∈ Finset.range (mR I.1), (aE I.1 r' j : ℝ) * p r')
    (hP : ∀ r < mR I.1,
      (0 < ∑ j : Fin I.1.circ.n, (aE I.1 r j.val : ℝ) * y j - bE I.1 r → p r = 1) ∧
      (∑ j : Fin I.1.circ.n, (aE I.1 r j.val : ℝ) * y j - bE I.1 r < 0 → p r = 0)) :
    y ∈ I.1.dom ∧ (x ∈ I.1.dom → y = x) := by
  classical
  obtain ⟨ys, hys, hmin, lam, hl0, hlact, hlsum, hlb⟩ := kkt I x hx
  have hΛ : (0 : ℝ) ≤ (Lam I.1 : ℝ) := by rw [Lam_cast]; positivity
  set m := mR I.1 with hm
  set δ : ℕ → ℝ := fun r => (Lam I.1 : ℝ) * p r - lam r with hδ
  have hw : ∀ j : Fin I.1.circ.n,
      ys j - y j = ∑ r ∈ Finset.range m, δ r * (aE I.1 r j : ℝ) := by
    intro j
    have h1 := hlsum j
    rw [hy j]
    simp only [hδ, sub_mul, Finset.sum_sub_distrib]
    rw [h1, Finset.mul_sum]
    have : ∑ i ∈ Finset.range m, (Lam I.1 : ℝ) * ((aE I.1 i j : ℝ) * p i) =
        ∑ i ∈ Finset.range m, (Lam I.1 : ℝ) * p i * (aE I.1 i j : ℝ) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hkey : ∑ j, (ys j - y j) ^ 2 = ∑ r ∈ Finset.range m, δ r *
      ((∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * ys j - bE I.1 r) -
        (∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * y j - bE I.1 r)) := by
    calc ∑ j, (ys j - y j) ^ 2 = ∑ j, (ys j - y j) * ∑ r ∈ Finset.range m,
          δ r * (aE I.1 r j : ℝ) := Finset.sum_congr rfl fun j _ => by rw [← hw j]; ring
      _ = ∑ r ∈ Finset.range m, δ r * ∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * (ys j - y j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hysr := (mem_dom_iff I.1 ys).mp hys
  have hterm : ∀ r ∈ Finset.range m, δ r *
      ((∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * ys j - bE I.1 r) -
        (∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * y j - bE I.1 r)) ≤ 0 := by
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    set a := ∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * ys j - bE I.1 r with ha
    set g := ∑ j : Fin I.1.circ.n, (aE I.1 r j : ℝ) * y j - bE I.1 r with hg
    have ha0 : a ≤ 0 := by have := hysr r hrm; linarith
    have hla : lam r * a = 0 := by
      by_cases h : lam r = 0
      · rw [h, zero_mul]
      · have := (hlact r h).2
        have : a = 0 := by rw [ha]; linarith
        rw [this, mul_zero]
    have hpa : (Lam I.1 : ℝ) * p r * a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hΛ (hp r).1) ha0
    have hgterm : -(δ r * g) ≤ 0 := by
      obtain ⟨hP1, hP0⟩ := hP r hrm
      rcases lt_trichotomy g 0 with hgn | hgz | hgp
      · have := hP0 hgn
        simp only [hδ, this, mul_zero, zero_sub]
        have := hl0 r
        nlinarith
      · rw [hgz, mul_zero, neg_zero]
      · have := hP1 hgp
        simp only [hδ, this, mul_one]
        have := hlb r
        nlinarith
    have : δ r * (a - g) = (Lam I.1 : ℝ) * p r * a - lam r * a - δ r * g := by
      simp only [hδ]; ring
    rw [this]; linarith
  have hsum0 : ∑ j, (ys j - y j) ^ 2 ≤ 0 := by
    rw [hkey]; exact Finset.sum_nonpos hterm
  have hyeq : y = ys := by
    funext j
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (ys j - y j))).mp
      (le_antisymm hsum0 (Finset.sum_nonneg fun j _ => sq_nonneg _)) j (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith
  refine ⟨hyeq ▸ hys, fun hxD => ?_⟩
  have h1 := hmin x hxD
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h1
  funext j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - ys j))).mp
    (le_antisymm h1 (Finset.sum_nonneg fun j _ => sq_nonneg _)) j (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  rw [hyeq]; linarith
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Proj2

section PK_Sol5_LPH
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
open FixpReciprocal
theorem box_bound (I : BasicInst) : (∀ x ∈ I.1.dom, ∀ j, |x j| ≤ (Bq I.1 : ℝ)) ∧
    (∀ r j, |aE I.1 r j| ≤ Bq I.1) ∧ (∀ r, |bE I.1 r| ≤ Bq I.1) :=
  LPH.box_bound' I
theorem projection (I : BasicInst) (x : Fin I.1.circ.n → ℝ) (hx : ∀ j, |x j| ≤ (Bq I.1 : ℝ))
    (p : ℕ → ℝ) (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (hP : ∀ r < mR I.1,
      let y : Fin I.1.circ.n → ℝ := fun j => x j - (Lam I.1 : ℝ) * ∑ r' ∈ Finset.range (mR I.1),
        (aE I.1 r' j : ℝ) * p r'
      (0 < ∑ j : Fin I.1.circ.n, (aE I.1 r j.val : ℝ) * y j - bE I.1 r → p r = 1) ∧
      (∑ j : Fin I.1.circ.n, (aE I.1 r j.val : ℝ) * y j - bE I.1 r < 0 → p r = 0)) :
    let y : Fin I.1.circ.n → ℝ := fun j => x j - (Lam I.1 : ℝ) * ∑ r' ∈ Finset.range (mR I.1),
        (aE I.1 r' j : ℝ) * p r'
    y ∈ I.1.dom ∧ (x ∈ I.1.dom → y = x) := by
  intro y
  exact LPH.proj_core I x hx p hp y (fun _ => rfl) hP
end OptCorrEqEFG.T5H

end PK_Sol5_LPH


