-- Prove2me | Definitions.hex_8e.hex_7b.Def_RNotes_P2M_PartI_entry_13_6_1_product_kinf_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_product_kinf_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:02:56.334558+00:00
-- url     : https://prove2.me/theorems/8e7b136f-8a7b-5232-b463-3aaefba83def
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_product_kinf
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_product_kinf` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_product_kinf of the rnote repository at 4d5ddaa8.

import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_6c.hex_03.Def_RNotes_P2M_PartI_corollary_13_2_1_location_r3
import Definitions.hex_2d.hex_8f.Def_RNotes_P2M_PartI_theorem_13_8_1_aux
import Definitions.hex_03.hex_51.Def_RNotes_P2M_PartI_theorem_13_6_1_aux_r3
import Definitions.hex_f6.hex_91.Def_RNotes_P2M_PartI_theorem_13_9_3_complete_r3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Part A of `entry_13_6_1_product`: the Hadamard product and zero set of `ch13KInf`,
from the Stieltjes--Wigert polynomials `ch13K` and their located zeros
(`corollary_13_2_1_location`, `theorem_13_6_1_core`).
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology

noncomputable section

/-- A1: the j-th zero of `ch13K q m` lies in the broad bracket
`[c1393Cut q (2*j+3), c1393Cut q (2*j+1)]`. -/
theorem kinf_K_root_exists (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4)
    (m j : ℕ) (hj : j < m) :
    ∃ x : ℝ, c1393Cut q (2*j+3) < x ∧ x < c1393Cut q (2*j+1) ∧
      ch13K (q:ℂ) m (x:ℂ) = 0 := by
  obtain ⟨x, hx⟩ := (corollary_13_2_1_location q hq0 hq1 m (j+1) (by omega) (by omega)).exists
  refine ⟨x, ?_, ?_, hx.2.2⟩
  · simpa only [c1393Cut, show 2*(j+1)+1 = 2*j+3 by omega] using hx.1
  · simpa only [c1393Cut, show 2*(j+1)-1 = 2*j+1 by omega] using hx.2.1

/-- A2: a degree-m polynomial with the m roots of `ch13K` equals the product. -/
theorem kinf_K_finite_product (q : ℝ) (hq0 : 0 < q) (hq : q < 1)
    (m : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, j < m → c1393Cut q (2*j+3) < r j ∧ r j < c1393Cut q (2*j+1) ∧
      ch13K (q:ℂ) m (r j:ℂ) = 0) (a : ℂ) :
    ch13K (q:ℂ) m a = ∏ j ∈ Finset.range m, (1-a/(r j:ℂ)) := by
  classical
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (m+1),
    Polynomial.C (ch13Gaussian (q:ℂ) m j * (q:ℂ)^(j*j+j))*Polynomial.X^j
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range m,
    (1-Polynomial.X*Polynomial.C ((r j:ℂ)⁻¹))
  have hP : P.natDegree ≤ m := by
    dsimp only [P]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hQ : Q.natDegree ≤ m := by
    dsimp only [Q]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range m, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      _ = m := by simp
  have hEP (z : ℂ) : P.eval z = ch13K (q:ℂ) m z := by
    simp [P, ch13K, Polynomial.eval_finsetSum, mul_assoc]
  have hEQ (z : ℂ) : Q.eval z =
      ∏ j ∈ Finset.range m, (1-z/(r j:ℂ)) := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]
  have hn (j : ℕ) (hj : j < m) : r j < 0 :=
    (hr j hj).2.1.trans (c1393Cut_neg q hq0 _)
  have hnc (j : ℕ) (hj : j < m) : (r j:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt (hn j hj))
  have hEP0 : P.eval 0 = 1 := by
    rw [hEP, ch13K]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [ch13Gaussian]
    · intro j hj hj0
      simp only [zero_pow hj0, mul_zero]
  have hEQ0 : Q.eval 0 = 1 := by rw [hEQ]; simp
  let z : Fin (m+1) → ℂ := fun i =>
    if i.val < m then (r i.val:ℂ) else 0
  have hinj : Function.Injective z := by
    intro i j hij
    apply Fin.ext
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · have hcast : (r i.val:ℂ) = (r j.val:ℂ) := by
        simpa only [z,if_pos hi,if_pos hj] using hij
      have hreal : r i.val=r j.val := by exact_mod_cast hcast
      by_contra hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · have hc := (c1393Cut_anti q hq0 hq).antitone
          (show 2*i.val+3 ≤ 2*j.val+1 by omega)
        linarith [(hr i.val hi).1,(hr j.val hj).2.1]
      · have hc := (c1393Cut_anti q hq0 hq).antitone
          (show 2*j.val+3 ≤ 2*i.val+1 by omega)
        linarith [(hr j.val hj).1,(hr i.val hi).2.1]
    · exact False.elim (hnc i.val hi (by simpa only [z,if_pos hi,if_neg hj] using hij))
    · exact False.elim (hnc j.val hj (by simpa only [z,if_neg hi,if_pos hj] using hij.symm))
    · omega
  have heval (i : Fin (m+1)) : P.eval (z i) = Q.eval (z i) := by
    by_cases hi : i.val < m
    · rw [show z i=(r i.val:ℂ) by simp [z,hi],hEP,hEQ]
      have h1 : ch13K (q:ℂ) m (r i.val:ℂ) = 0 := (hr i.val hi).2.2
      have h2 : (∏ j ∈ Finset.range m, (1-(r i.val:ℂ)/(r j:ℂ))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
        rw [div_self (hnc i.val hi),sub_self]
      rw [h1,h2]
    · rw [show z i=0 by simp [z,hi],hEP0,hEQ0]
  have hPQ : P=Q :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q hinj heval
      (by simpa using Nat.lt_succ_of_le (max_le hP hQ))
  rw [← hEP,hPQ,hEQ]

/-- A3: `ch13K q m` tends to `ch13KInf q` as `m → ∞`, pointwise in `z`. -/
theorem kinf_K_tendsto (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (z : ℂ) :
    Tendsto (fun m : ℕ => ch13K (q:ℂ) m z) atTop (𝓝 (ch13KInf (q:ℂ) z)) := by
  classical
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq
  obtain ⟨B, hB⟩ := t1381_uniform_bound (q:ℂ) hqC
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  let f : ℕ → ℕ → ℂ := fun m j =>
    if j ≤ m then ch13Gaussian (q:ℂ) m j * (q:ℂ)^(j*j+j) * z^j else 0
  have hf_fin : ∀ m : ℕ, (∑' j : ℕ, f m j) = ch13K (q:ℂ) m z := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m+1)) (fun j hj => by
      simp only [Finset.mem_range] at hj
      have : ¬ j ≤ m := by omega
      simp only [f, if_neg this])]
    rw [ch13K]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f, if_pos (by simpa [Finset.mem_range] using hj)]
  have hpoint : ∀ j : ℕ, Tendsto (fun m : ℕ => f m j) atTop
      (𝓝 ((q:ℂ)^(j*j+j) * z^j / qPoch (q:ℂ) (q:ℂ) j)) := by
    intro j
    have hfin : ∀ᶠ m : ℕ in atTop,
        f m j = ch13Gaussian (q:ℂ) m j * ((q:ℂ)^(j*j+j) * z^j) := by
      filter_upwards [eventually_ge_atTop j] with m hm
      simp only [f, if_pos hm]
      ring
    have h1 : Tendsto (fun m : ℕ => ch13Gaussian (q:ℂ) m j) atTop
        (𝓝 ((RNotes.Upstream.finiteQPoch (q:ℂ) (q:ℂ) j)⁻¹)) := by
      have heq : (fun m : ℕ => ch13Gaussian (q:ℂ) m j) =
          (fun m : ℕ => RNotes.Upstream.gaussianBinomial (q:ℂ) m j) := by
        funext m; exact t1381_gauss_eq (q:ℂ) m j
      rw [heq]
      exact t1381_pointwise (q:ℂ) hqC j
    have hconst : Tendsto (fun m : ℕ => (q:ℂ)^(j*j+j) * z^j) atTop
        (𝓝 ((q:ℂ)^(j*j+j) * z^j)) := tendsto_const_nhds
    have hlim := h1.mul hconst
    have hval : (RNotes.Upstream.finiteQPoch (q:ℂ) (q:ℂ) j)⁻¹ *
        ((q:ℂ)^(j*j+j) * z^j) =
        (q:ℂ)^(j*j+j) * z^j / qPoch (q:ℂ) (q:ℂ) j := by
      rw [RNotes.finiteQPoch_eq_prod_range]
      simp only [qPoch]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfin] with m hm
    exact hm.symm
  have hmajor : Summable (fun j : ℕ => B * (q^(j*j+j) * ‖z‖^j)) := by
    have h := t1381_summable_norm (q:ℂ) ((q:ℂ)*z) hqC
    have h' : Summable (fun j : ℕ => q^(j*j) * (q * ‖z‖)^j) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, norm_mul, mul_pow] using h
    have h'' : Summable (fun j : ℕ => q^(j*j+j) * ‖z‖^j) := by
      refine h'.congr (fun j => ?_)
      rw [mul_pow, ← mul_assoc, ← pow_add]
    exact h''.mul_left B
  have hb : ∀ m j : ℕ, ‖f m j‖ ≤ B * (q^(j*j+j) * ‖z‖^j) := by
    intro m j
    by_cases hj : j ≤ m
    · simp only [f, if_pos hj, norm_mul, norm_pow]
      have hG : ‖ch13Gaussian (q:ℂ) m j‖ ≤ B := by
        rw [t1381_gauss_eq]
        exact hB m j
      have hqp : ‖(q:ℂ)‖ ^ (j*j+j) = q^(j*j+j) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      rw [hqp]
      have h1 : ‖ch13Gaussian (q:ℂ) m j‖ * (q^(j*j+j) * ‖z‖^j) ≤
          B * (q^(j*j+j) * ‖z‖^j) :=
        mul_le_mul_of_nonneg_right hG
          (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (norm_nonneg z) j))
      simpa only [mul_assoc] using h1
    · simp only [f, if_neg hj, norm_zero]
      exact mul_nonneg hB0 (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (norm_nonneg z) j))
  have ht := tendsto_tsum_of_dominated_convergence hmajor hpoint (Eventually.of_forall hb)
  rw [show (fun m : ℕ => ∑' j : ℕ, f m j) = (fun m : ℕ => ch13K (q:ℂ) m z) from
      funext hf_fin,
    show (∑' j : ℕ, (q:ℂ)^(j*j+j) * z^j / qPoch (q:ℂ) (q:ℂ) j) =
      ch13KInf (q:ℂ) z from rfl] at ht
  exact ht

/-- The roots are negative. -/
theorem kinf_Root_neg (q : ℝ) (hq0 : 0 < q) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1))) : x < 0 :=
  hx.2.trans_lt (c1393Cut_neg q hq0 _)

/-- Factor bound on the broad bracket. -/
theorem kinf_Factor_bound (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (a : ℂ)
    (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1))) :
    ‖-(a/(x:ℂ))‖ ≤ ‖a‖*q^j := by
  have hn := kinf_Root_neg q hq0 j hx
  have hle : (q^(2*j+1))⁻¹ ≤ -x := by
    have hh := hx.2
    unfold c1393Cut at hh
    linarith
  have hi : (-x)⁻¹ ≤ q^(2*j+1) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hq0 (2*j+1))) hle
  rw [norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hn,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (hi.trans (pow_le_pow_of_le_one hq0.le hq.le (by omega))) (norm_nonneg a)

/-- Summability of the factors. -/
theorem kinf_Factor_summable (q : ℝ) (hq0 : 0 < q) (hq : q < 1)
    (v : ℕ → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1))) (a : ℂ) :
    Summable (fun j : ℕ => ‖-(a/(v j:ℂ))‖) := by
  apply ((summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact kinf_Factor_bound q hq0 hq a j (hv j)

/-- A4: the infinite product representation of `ch13KInf`. -/
theorem kinf_limit_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    ∃ v : ℕ → ℝ,
      (∀ j, v j ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1))) ∧
      (∀ a : ℂ, Multipliable (fun j : ℕ => 1-a/(v j:ℂ)) ∧
        ch13KInf (q:ℂ) a = ∏' j : ℕ, (1-a/(v j:ℂ))) := by
  classical
  have hq : q < 1 := by linarith
  have hex (m j : ℕ) : ∃ x : ℝ,
      x ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1)) ∧
      (j < m → c1393Cut q (2*j+3) < x ∧ x < c1393Cut q (2*j+1) ∧
        ch13K (q:ℂ) m x = 0) := by
    by_cases hj : j < m
    · obtain ⟨x,hl,hu,hx⟩ := kinf_K_root_exists q hq0 hq1 m j hj
      exact ⟨x,⟨hl.le,hu.le⟩,fun _ => ⟨hl,hu,hx⟩⟩
    · exact ⟨c1393Cut q (2*j+1),
        ⟨(c1393Cut_anti q hq0 hq).antitone (by omega),le_rfl⟩,
        fun h => False.elim (hj h)⟩
  choose r hr using hex
  have hfinite (m : ℕ) (a : ℂ) :
      ch13K (q:ℂ) m a = ∏ j ∈ Finset.range m, (1-a/(r m j:ℂ)) :=
    kinf_K_finite_product q hq0 hq m (r m) (fun j hj => (hr m j).2 hj) a
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let box : Set (ℕ → ℝ) := {v | ∀ j,
    v j ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1))}
  have hcompact : IsCompact box := by
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmem : (↑(U.map r) : Filter (ℕ → ℝ)) ≤ 𝓟 box := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    change ∀ᶠ m in (↑U : Filter ℕ), r m ∈ box
    exact Eventually.of_forall (fun m j => (hr m j).1)
  obtain ⟨v,hv,hlim⟩ := hcompact.ultrafilter_le_nhds (U.map r) hmem
  have hvlim : Tendsto r (↑U : Filter ℕ) (𝓝 v) := hlim
  have hvj (j : ℕ) : Tendsto (fun m => r m j) (↑U : Filter ℕ) (𝓝 (v j)) :=
    (tendsto_pi_nhds.mp hvlim) j
  change ∀ j, v j ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1)) at hv
  refine ⟨v,hv,?_⟩
  intro a
  let w : ℕ → ℕ → ℂ := fun m j => if j < m then -(a/(r m j:ℂ)) else 0
  let W : ℕ → ℂ := fun j => -(a/(v j:ℂ))
  have hmajor : Summable (fun j : ℕ => ‖a‖*q^j) :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖
  have hb (m j : ℕ) : ‖w m j‖ ≤ ‖a‖*q^j := by
    by_cases hj : j < m
    · simpa only [w,if_pos hj] using kinf_Factor_bound q hq0 hq a j (hr m j).1
    · simp only [w,if_neg hj,norm_zero]
      positivity
  have hw (m : ℕ) : Summable (fun j => ‖w m j‖) := by
    apply hmajor.of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hb m j
  have hW : Summable (fun j => ‖W j‖) := kinf_Factor_summable q hq0 hq v hv a
  have hp (j : ℕ) : Tendsto (fun m => w m j) (↑U : Filter ℕ) (𝓝 (W j)) := by
    have hz : (v j:ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt (kinf_Root_neg q hq0 j (hv j)))
    have hcast : Tendsto (fun m => (r m j:ℂ)) (↑U : Filter ℕ) (𝓝 (v j:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hvj j)
    have ht : Tendsto (fun m => -(a/(r m j:ℂ))) (↑U : Filter ℕ) (𝓝 (W j)) :=
      (tendsto_const_nhds.div hcast hz).neg
    apply ht.congr'
    filter_upwards [(eventually_gt_atTop j).filter_mono hU] with m hm
    simp only [w,if_pos hm]
  have hdom : Summable (fun s : Finset ℕ => ∏ j ∈ s, (‖a‖*q^j)) :=
    summable_finsetProd_of_summable_nonneg (fun j => by positivity) hmajor
  have hprod : Tendsto (fun m => ∑' s : Finset ℕ, ∏ j ∈ s, w m j)
      (↑U : Filter ℕ) (𝓝 (∑' s : Finset ℕ, ∏ j ∈ s, W j)) := by
    apply tendsto_tsum_of_dominated_convergence hdom
    · intro s
      apply tendsto_finsetProd
      intro j hj
      exact hp j
    · exact Eventually.of_forall (fun m s =>
        (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hb m j)))
  have hrow (m : ℕ) : (∑' s : Finset ℕ, ∏ j ∈ s, w m j) =
      ∏ j ∈ Finset.range m, (1-a/(r m j:ℂ)) := by
    rw [← tprod_one_add (summable_finsetProd_of_summable_norm (hw m))]
    have hcut : (∏' j : ℕ, (1+w m j)) =
        ∏ j ∈ Finset.range m, (1+w m j) := by
      apply tprod_eq_prod
      intro j hj
      have hj' : ¬ j < m := by simpa only [Finset.mem_range] using hj
      simp only [w,if_neg hj',add_zero]
    rw [hcut]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [w,if_pos (Finset.mem_range.mp hj),sub_eq_add_neg]
  have hsum : Tendsto (fun m : ℕ =>
      ch13K (q:ℂ) m a) (↑U : Filter ℕ)
      (𝓝 (ch13KInf (q:ℂ) a)) :=
    (kinf_K_tendsto q hq0 hq a).mono_left hU
  have hh := tendsto_nhds_unique hsum
    (hprod.congr (fun m => (hrow m).trans (hfinite m a).symm))
  rw [← tprod_one_add (summable_finsetProd_of_summable_norm hW)] at hh
  refine ⟨?_,?_⟩
  · exact (multipliable_one_add_of_summable hW).congr
      (fun j => by simp only [W,sub_eq_add_neg])
  · simpa only [W,sub_eq_add_neg] using hh

/-- A5: the roots `v` from A4 are the `ch13KInfRoot`. -/
theorem kinf_identify_root (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (v : ℕ → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (c1393Cut q (2*j+3)) (c1393Cut q (2*j+1)))
    (hprod : ∀ a : ℂ, Multipliable (fun j : ℕ => 1-a/(v j:ℂ)) ∧
      ch13KInf (q:ℂ) a = ∏' j : ℕ, (1-a/(v j:ℂ))) (j : ℕ) :
    ch13KInfRoot q (j+1) = v j := by
  classical
  have hq : q < 1 := by linarith
  let x := ch13KInfRoot q (j+1)
  have hx : c1393Cut q (2*j+2) < x ∧ x < c1393Cut q (2*j+1) ∧
      ch13KInf (q:ℂ) (x:ℂ) = 0 := by
    obtain ⟨h1,h2,h3⟩ := theorem_13_6_1_core q hq0 hq1 (j+1) (by omega)
    refine ⟨?_,?_,h3⟩
    · simpa only [c1393Cut, show 2*(j+1) = 2*j+2 by omega] using h1
    · simpa only [c1393Cut, show 2*(j+1)-1 = 2*j+1 by omega] using h2
  have hzero : (∏' n : ℕ, (1-(x:ℂ)/(v n:ℂ)))=0 :=
    (hprod (x:ℂ)).2.symm.trans hx.2.2
  have hz : ∃ n : ℕ, 1-(x:ℂ)/(v n:ℂ)=0 := by
    by_contra! hn
    have hh := tprod_one_add_ne_zero_of_summable
      (f := fun n : ℕ => -((x:ℂ)/(v n:ℂ)))
      (fun n => by simpa only [sub_eq_add_neg] using hn n)
      (kinf_Factor_summable q hq0 hq v hv (x:ℂ))
    exact hh (by simpa only [sub_eq_add_neg] using hzero)
  obtain ⟨n,hn⟩ := hz
  have hvn : (v n:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt (kinf_Root_neg q hq0 n (hv n)))
  have hec : (x:ℂ)=(v n:ℂ) := by
    have hh := (div_eq_iff hvn).mp (sub_eq_zero.mp hn).symm
    simpa only [one_mul] using hh
  have he : x=v n := by exact_mod_cast hec
  have hnj : n=j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc := (c1393Cut_anti q hq0 hq).antitone
        (show 2*n+3 ≤ 2*j+1 by omega)
      linarith [(hv n).1,hx.2.1]
    · have hc := (c1393Cut_anti q hq0 hq).antitone
        (show 2*j+3 ≤ 2*n+1 by omega)
      have hc2 : c1393Cut q (2*j+2) > c1393Cut q (2*j+3) :=
        c1393Cut_anti q hq0 hq (by omega)
      linarith [(hv n).2,hx.1,hc2]
  rw [hnj] at he
  exact he

/-- A6: the Hadamard product for `ch13KInf` and the zero set. -/
theorem kinf_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (z : ℂ) :
    Multipliable (fun j : ℕ => 1 - z/(ch13KInfRoot q (j+1) : ℂ)) ∧
      ch13KInf (q:ℂ) z = ∏' j : ℕ, (1-z/(ch13KInfRoot q (j+1) : ℂ)) := by
  obtain ⟨v,hv,hprod⟩ := kinf_limit_product q hq0 hq1
  have hroot : ∀ j, ch13KInfRoot q (j+1) = v j :=
    kinf_identify_root q hq0 hq1 v hv hprod
  have hcongr : (fun j : ℕ => 1 - z/(v j:ℂ)) =
      (fun j : ℕ => 1 - z/(ch13KInfRoot q (j+1):ℂ)) := by
    funext j; rw [hroot j]
  rw [← hcongr]
  exact hprod z

/-- The roots are negative, hence nonzero. -/
theorem kinf_root_neg (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (M : ℕ) (hM : 0 < M) : ch13KInfRoot q M < 0 := by
  exact lt_trans (theorem_13_6_1_core q hq0 hq1 M hM).2.1 (c1393Cut_neg q hq0 _)

/-- A6: the zeros of `ch13KInf` are exactly the roots. -/
theorem kinf_zero_iff (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (z : ℂ)
    (hz : ch13KInf (q:ℂ) z = 0) :
    ∃ M : ℕ, 0 < M ∧ z = (ch13KInfRoot q M : ℂ) := by
  obtain ⟨v,hv,hprod⟩ := kinf_limit_product q hq0 hq1
  have hroot : ∀ j, ch13KInfRoot q (j+1) = v j :=
    kinf_identify_root q hq0 hq1 v hv hprod
  have hzero : (∏' n : ℕ, (1-z/(v n:ℂ))) = 0 := by
    rw [← (hprod z).2]
    exact hz
  have hz' : ∃ n : ℕ, 1-z/(v n:ℂ)=0 := by
    by_contra! hn
    have hh := tprod_one_add_ne_zero_of_summable
      (f := fun n : ℕ => -(z/(v n:ℂ)))
      (fun n => by simpa only [sub_eq_add_neg] using hn n)
      (kinf_Factor_summable q hq0 (by linarith) v hv z)
    exact hh (by simpa only [sub_eq_add_neg] using hzero)
  obtain ⟨n,hn⟩ := hz'
  refine ⟨n+1, by omega, ?_⟩
  have hvn : (v n:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt (kinf_Root_neg q hq0 n (hv n)))
  have hec : z=(v n:ℂ) := by
    have hh := (div_eq_iff hvn).mp (sub_eq_zero.mp hn).symm
    simpa only [one_mul] using hh
  rw [hec, ← hroot n]

end
end RamanujanLostNotebook.PartI


