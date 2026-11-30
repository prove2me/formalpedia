-- Prove2me | solution 1 for CaiZhuInfo.Matrix.Supplement.shannon_to_min_entropy_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:38:43.722365+00:00
-- url     : https://prove2.me/submissions/04bd7adf-9ca7-41d2-9897-fead108f4843

import Mathlib
import Theorems.hex_a2.hex_be.Thm_CaiZhuInfo_Matrix_threshold_sum_bound
import Theorems.hex_34.hex_e5.Thm_CaiZhuInfo_Matrix_layer_decomposition
import Theorems.hex_76.hex_4d.Thm_CaiZhuInfo_Matrix_layer_scale_entropy
import Definitions.hex_6d.hex_73.Def_CaiZhuInfo_Matrix_compoundPoissonPoint

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZ_T11
variable {G : Type}

noncomputable def sEquiv (Q : PMF G) (hQ : Q.support.Finite) :
    Fin hQ.toFinset.card ≃ hQ.toFinset := hQ.toFinset.equivFin.symm

noncomputable def sortPerm (Q : PMF G) (hQ : Q.support.Finite) :
    Equiv.Perm (Fin hQ.toFinset.card) :=
  Tuple.sort (fun i => OrderDual.toDual (Q (sEquiv Q hQ i)))

noncomputable def pt (Q : PMF G) (hQ : Q.support.Finite) (i : Fin hQ.toFinset.card) : G :=
  (sEquiv Q hQ (sortPerm Q hQ i) : G)

theorem pt_injective (Q : PMF G) (hQ : Q.support.Finite) : Function.Injective (pt Q hQ) := by
  intro i j h
  unfold pt at h
  have := Subtype.val_injective h
  exact (sortPerm Q hQ).injective ((sEquiv Q hQ).injective this)

theorem pt_covers (Q : PMF G) (hQ : Q.support.Finite) (g : G) :
    Q g ≠ 0 ↔ ∃ i, pt Q hQ i = g := by
  constructor
  · intro hg
    have hm : g ∈ hQ.toFinset := by simpa [Set.Finite.mem_toFinset] using hg
    refine ⟨(sortPerm Q hQ).symm ((sEquiv Q hQ).symm ⟨g, hm⟩), ?_⟩
    simp [pt]
  · rintro ⟨i, rfl⟩
    have hm := (sEquiv Q hQ (sortPerm Q hQ i)).2
    rw [Set.Finite.mem_toFinset] at hm
    exact (PMF.mem_support_iff _ _).1 hm

theorem pt_decreasing (Q : PMF G) (hQ : Q.support.Finite) (i j : Fin hQ.toFinset.card)
    (hij : i ≤ j) : Q (pt Q hQ j) ≤ Q (pt Q hQ i) := by
  have := Tuple.monotone_sort (fun i => OrderDual.toDual (Q (sEquiv Q hQ i))) hij
  exact this

noncomputable def mkLayer (Q : PMF G) (hQ : Q.support.Finite) : LayerData G where
  Q := Q
  length := hQ.toFinset.card
  point := pt Q hQ
  injective := pt_injective Q hQ
  covers := pt_covers Q hQ
  decreasing := pt_decreasing Q hQ


section Layer
variable (L : LayerData G)

theorem card_layer (i : Fin L.length) : (L.layer i).card = i.val + 1 := by
  unfold LayerData.layer
  rw [Finset.card_image_of_injective _ L.injective]
  have : (Finset.univ.filter fun j : Fin L.length => j ≤ i) = Finset.Iic i := by
    ext j; simp
  rw [this, Fin.card_Iic]

theorem layer_nonempty (i : Fin L.length) : (L.layer i).Nonempty := by
  rw [← Finset.card_pos, card_layer]; omega

noncomputable def U (i : Fin L.length) : PMF G :=
  PMF.uniformOfFinset (L.layer i) (layer_nonempty L i)

theorem U_apply (i : Fin L.length) (g : G) :
    U L i g = if g ∈ L.layer i then ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  unfold U
  rw [PMF.uniformOfFinset_apply, card_layer]

theorem U_le (i : Fin L.length) (g : G) : U L i g ≤ ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [U_apply]; split_ifs <;> simp

theorem U_toReal (i : Fin L.length) (g : G) : (U L i g).toReal = L.layerMass i g := by
  rw [U_apply]; unfold LayerData.layerMass
  split_ifs
  · rw [ENNReal.toReal_inv]
    congr 1
    rw [ENNReal.toReal_natCast]; push_cast; ring
  · simp

variable [Group G]

noncomputable def Wt : PMF (Fin L.length) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (L.weight i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (layer_decomposition L).1 i),
      (layer_decomposition L).2.1, ENNReal.ofReal_one])

theorem Wt_apply (i : Fin L.length) : Wt L i = ENNReal.ofReal (L.weight i) := rfl

theorem Q_eq_bind : L.Q = (Wt L).bind (U L) := by
  ext g
  rw [PMF.bind_apply, tsum_fintype]
  have h1 : L.Q g = ENNReal.ofReal (mass L.Q g) := by
    unfold mass; rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [h1, (layer_decomposition L).2.2 g, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul ((layer_decomposition L).1 i), Wt_apply, ← U_toReal,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · intro i _
    refine mul_nonneg ((layer_decomposition L).1 i) ?_
    rw [← U_toReal]; exact ENNReal.toReal_nonneg

end Layer


section Joint
variable [Group G]

def ell (L : LayerData G) (i : Fin L.length) : ℕ := Nat.log2 (i.val + 1)

noncomputable def step (L : LayerData G) (p : G × ℕ) : PMF (G × ℕ) :=
  (Wt L).bind (fun i => (U L i).map (fun x => (p.1 * x, max p.2 (ell L i))))

variable (Lf : ℕ → LayerData G)

noncomputable def T : ℕ → PMF (G × ℕ)
  | 0 => PMF.pure (1, 0)
  | k + 1 => (T k).bind (step (Lf k))

noncomputable def Cseq (A : ℕ → PMF G) : ℕ → PMF G
  | 0 => PMF.pure 1
  | k + 1 => convolution (Cseq A k) (A k)

theorem T_fst (k : ℕ) : (T Lf k).map Prod.fst = Cseq (fun j => (Lf j).Q) k := by
  induction k with
  | zero => simp [T, Cseq, PMF.pure_map]
  | succ k ih =>
    rw [T, Cseq, CaiZhuInfo.Matrix.convolution, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext p
    simp only [Function.comp, step, PMF.map_bind, PMF.map_comp]
    rw [Q_eq_bind (Lf k), PMF.map_bind]
    rfl

theorem map_apply' (V : PMF G) (a b : G) (c d : ℕ) :
    (V.map (fun x => (a * x, c))) (b, d) = if d = c then V (a⁻¹ * b) else 0 := by
  rw [PMF.map_apply]
  rw [tsum_eq_single (a⁻¹ * b)]
  · by_cases h : d = c
    · simp [h]
    · simp [h]
  · intro x hx
    rw [if_neg]
    intro h
    apply hx
    have h1 : b = a * x := (Prod.ext_iff.1 h).1
    rw [h1, inv_mul_cancel_left]

theorem swap3 {α β γ : Type} (f : α → β → γ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, f a b c = ∑' c, ∑' b, ∑' a, f a b c := by
  have h1 : ∀ a, ∑' b, ∑' c, f a b c = ∑' c, ∑' b, f a b c := fun a => ENNReal.tsum_comm
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  congr 1; funext c
  exact ENNReal.tsum_comm

theorem T_succ_apply (k : ℕ) (g' : G) (m' : ℕ) :
    T Lf (k + 1) (g', m') = ∑' i, Wt (Lf k) i * ∑' m,
      (if m' = max m (ell (Lf k) i) then ∑' g, T Lf k (g, m) * U (Lf k) i (g⁻¹ * g') else 0) := by
  rw [T, PMF.bind_apply]
  simp only [step, PMF.bind_apply, map_apply']
  rw [ENNReal.tsum_prod' (α := G) (β := ℕ)]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [swap3]
  congr 1; funext i
  congr 1; funext m
  split_ifs with h
  · rw [← ENNReal.tsum_mul_left]
    congr 1; funext g
    ring
  · simp

noncomputable def S (k m : ℕ) : ℝ≥0∞ := ∑' g, T Lf k (g, m)

theorem sum_U_left (L : LayerData G) (i : Fin L.length) (g' : G) : ∑' g, U L i (g⁻¹ * g') = 1 := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft g')
  rw [← Equiv.tsum_eq e]
  have : ∀ y, U L i ((e y)⁻¹ * g') = U L i y := by
    intro y; congr 1; simp [e, mul_assoc]
  simp_rw [this]
  exact PMF.tsum_coe _

theorem sum_U_right (L : LayerData G) (i : Fin L.length) (g : G) : ∑' g', U L i (g⁻¹ * g') = 1 := by
  rw [← Equiv.tsum_eq (Equiv.mulLeft g)]
  have : ∀ y, U L i (g⁻¹ * (Equiv.mulLeft g y)) = U L i y := by
    intro y; congr 1; simp
  simp_rw [this]
  exact PMF.tsum_coe _

theorem tsum_ite_const {α : Type} (c : Prop) [Decidable c] (f : α → ℝ≥0∞) :
    (∑' x, if c then f x else 0) = if c then ∑' x, f x else 0 := by
  split_ifs <;> simp

theorem S_zero (m : ℕ) : S Lf 0 m = if m = 0 then 1 else 0 := by
  unfold S
  simp only [T, PMF.pure_apply]
  rw [tsum_eq_single 1]
  · by_cases h : m = 0 <;> simp [h, Prod.ext_iff]
  · intro g hg; simp [Prod.ext_iff, hg]

theorem S_succ (k m' : ℕ) : S Lf (k + 1) m' =
    ∑' i, Wt (Lf k) i * ∑' m, (if m' = max m (ell (Lf k) i) then S Lf k m else 0) := by
  unfold S
  simp_rw [T_succ_apply]
  rw [ENNReal.tsum_comm]
  congr 1; funext i
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  congr 1; funext m
  rw [tsum_ite_const]
  split_ifs
  · rw [ENNReal.tsum_comm]
    congr 1; funext g
    rw [ENNReal.tsum_mul_left, sum_U_right, mul_one]
  · rfl

theorem two_pow_ell_le (L : LayerData G) (i : Fin L.length) : 2 ^ ell L i ≤ i.val + 1 := by
  unfold ell
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)

theorem inv_le_half_pow (L : LayerData G) (i : Fin L.length) :
    ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (2⁻¹ : ℝ≥0∞) ^ ell L i := by
  rw [← ENNReal.inv_pow]
  apply ENNReal.inv_le_inv.2
  have := two_pow_ell_le L i
  exact_mod_cast this

theorem inner_bound (k : ℕ) (hT : ∀ g m, T Lf k (g, m) ≤ S Lf k m * 2⁻¹ ^ m)
    (i : Fin (Lf k).length) (m : ℕ) (g' : G) :
    ∑' g, T Lf k (g, m) * U (Lf k) i (g⁻¹ * g') ≤ S Lf k m * 2⁻¹ ^ max m (ell (Lf k) i) := by
  rcases le_total m (ell (Lf k) i) with h | h
  · rw [max_eq_right h]
    calc ∑' g, T Lf k (g, m) * U (Lf k) i (g⁻¹ * g') ≤ ∑' g, T Lf k (g, m) * 2⁻¹ ^ ell (Lf k) i :=
          ENNReal.tsum_le_tsum fun g =>
            mul_le_mul_right ((U_le (Lf k) i _).trans (inv_le_half_pow (Lf k) i)) _
      _ = S Lf k m * 2⁻¹ ^ ell (Lf k) i := by rw [ENNReal.tsum_mul_right]; rfl
  · rw [max_eq_left h]
    calc ∑' g, T Lf k (g, m) * U (Lf k) i (g⁻¹ * g') ≤
          ∑' g, S Lf k m * 2⁻¹ ^ m * U (Lf k) i (g⁻¹ * g') :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hT g m) _
      _ = S Lf k m * 2⁻¹ ^ m := by rw [ENNReal.tsum_mul_left, sum_U_left, mul_one]

theorem T_bound (k : ℕ) : ∀ g m, T Lf k (g, m) ≤ S Lf k m * 2⁻¹ ^ m := by
  induction k with
  | zero =>
    intro g m
    rw [S_zero]
    simp only [T, PMF.pure_apply]
    by_cases h : (g, m) = (1, 0)
    · have hm : m = 0 := (Prod.ext_iff.1 h).2
      have hg : g = 1 := (Prod.ext_iff.1 h).1
      simp [hg, hm]
    · simp [h]
  | succ k ih =>
    intro g' m'
    rw [T_succ_apply, S_succ, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun m => ?_) _
    split_ifs with hc
    · rw [hc]; exact inner_bound Lf k ih i m g'
    · simp only [zero_mul, le_refl]

theorem cp_apply (k : ℕ) (g : G) : Cseq (fun j => (Lf j).Q) k g = ∑' m, T Lf k (g, m) := by
  rw [← T_fst, PMF.map_apply, ENNReal.tsum_prod' (α := G) (β := ℕ)]
  rw [tsum_eq_single g]
  · congr 1; funext m; simp
  · intro g0 hg0
    simp [Ne.symm hg0]

theorem cp_le (k : ℕ) (g : G) : Cseq (fun j => (Lf j).Q) k g ≤ ∑' m, S Lf k m * 2⁻¹ ^ m := by
  rw [cp_apply]
  exact ENNReal.tsum_le_tsum fun m => T_bound Lf k g m

section Supp
variable (n : ℕ) (hell : ∀ j i, ell (Lf j) i ≤ n)
include hell

theorem S_zero_of_gt (k m : ℕ) (hm : n < m) : S Lf k m = 0 := by
  induction k generalizing m with
  | zero => rw [S_zero, if_neg (by omega)]
  | succ k ih =>
    rw [S_succ]
    refine ENNReal.tsum_eq_zero.2 fun i => ?_
    rw [ENNReal.tsum_eq_zero.2, mul_zero]
    intro m0
    split_ifs with hc
    · have h1 := hell k i
      have : max m0 (ell (Lf k) i) = m0 := by
        rcases le_total m0 (ell (Lf k) i) with h | h
        · rw [max_eq_right h] at hc; omega
        · exact max_eq_left h
      rw [this] at hc
      rw [← hc]; exact ih m hm
    · rfl

end Supp

noncomputable def cE (L : LayerData G) (r : ℕ) : ℝ≥0∞ :=
  ∑' i, Wt L i * (if ell L i ≤ r then 1 else 0)

noncomputable def Fc (k r : ℕ) : ℝ≥0∞ := ∑' m, if m ≤ r then S Lf k m else 0

theorem Fc_zero (r : ℕ) : Fc Lf 0 r = 1 := by
  unfold Fc
  rw [tsum_eq_single 0]
  · simp [S_zero]
  · intro m hm; simp [S_zero, hm]

theorem Fc_succ (k r : ℕ) : Fc Lf (k + 1) r = cE (Lf k) r * Fc Lf k r := by
  unfold Fc cE
  have step1 : ∀ m', (if m' ≤ r then S Lf (k + 1) m' else 0) =
      ∑' i, ∑' m, (if m' ≤ r ∧ m' = max m (ell (Lf k) i) then Wt (Lf k) i * S Lf k m else 0) := by
    intro m'
    rw [S_succ]
    by_cases hr : m' ≤ r
    · rw [if_pos hr]
      congr 1; funext i
      rw [← ENNReal.tsum_mul_left]
      congr 1; funext m
      by_cases hc : m' = max m (ell (Lf k) i)
      · rw [if_pos hc, if_pos ⟨hr, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
    · simp [hr]
  simp_rw [step1]
  rw [swap3]
  have step3 : ∀ i m, (∑' m' : ℕ, (if m' ≤ r ∧ m' = max m (ell (Lf k) i) then
      Wt (Lf k) i * S Lf k m else 0))
      = (Wt (Lf k) i * (if ell (Lf k) i ≤ r then 1 else 0)) * (if m ≤ r then S Lf k m else 0) := by
    intro i m
    rw [tsum_eq_single (max m (ell (Lf k) i))]
    · by_cases h1 : m ≤ r <;> by_cases h2 : ell (Lf k) i ≤ r <;> simp [h1, h2, max_le_iff]
    · intro m' hm'; rw [if_neg (fun h => hm' h.2)]
  simp_rw [step3, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

theorem Fc_prod (k r : ℕ) : Fc Lf k r = ∏ j ∈ Finset.range k, cE (Lf j) r := by
  induction k with
  | zero => rw [Fc_zero, Finset.prod_range_zero]
  | succ k ih => rw [Fc_succ, ih, Finset.prod_range_succ, mul_comm]

theorem Fc_eq_sum (k r : ℕ) : Fc Lf k r = ∑ m ∈ Finset.range (r + 1), S Lf k m := by
  unfold Fc
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hm)]
  · intro m hm
    rw [if_neg]
    simpa [Nat.lt_succ_iff] using hm

theorem S_le_one (k m : ℕ) : S Lf k m ≤ 1 := by
  unfold S
  calc ∑' g, T Lf k (g, m) ≤ ∑' p : G × ℕ, T Lf k p :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun g => (g, m))
          (fun a b h => (Prod.ext_iff.1 h).1) _
    _ = 1 := PMF.tsum_coe _

theorem S_ne_top (k m : ℕ) : S Lf k m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (S_le_one Lf k m)

noncomputable def c (L : LayerData G) (r : ℕ) : ℝ := ∑ i, L.weight i * (if ell L i ≤ r then 1 else 0)

theorem cE_toReal (L : LayerData G) (r : ℕ) : (cE L r).toReal = c L r := by
  unfold cE c
  rw [tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, Wt_apply, ENNReal.toReal_ofReal ((layer_decomposition L).1 i)]
    split_ifs <;> simp
  · intro i _
    exact ENNReal.mul_ne_top (by rw [Wt_apply]; exact ENNReal.ofReal_ne_top) (by split_ifs <;> simp)

theorem cum_real (k r : ℕ) :
    ∑ m ∈ Finset.range (r + 1), (S Lf k m).toReal = ∏ j ∈ Finset.range k, c (Lf j) r := by
  rw [← ENNReal.toReal_sum (fun m _ => S_ne_top Lf k m), ← Fc_eq_sum, Fc_prod, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => cE_toReal _ r

theorem abel (a : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), a m * (2⁻¹ : ℝ) ^ m =
      (2⁻¹ : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), a m +
        ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * ∑ m ∈ Finset.range (r + 1), a m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r => (2⁻¹ : ℝ) ^ (r + 1) * _),
      Finset.sum_range_succ (fun m => a m) (n + 1)]
    ring

section Real
variable (n : ℕ) (hell : ∀ j i, ell (Lf j) i ≤ n)
include hell

noncomputable def E (k : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), (S Lf k m).toReal * (2⁻¹ : ℝ) ^ m

theorem mass_cp_le (k : ℕ) (g : G) : mass (Cseq (fun j => (Lf j).Q) k) g ≤ E Lf n k := by
  unfold mass E
  have h1 := cp_le Lf k g
  rw [tsum_eq_sum (s := Finset.range (n + 1))] at h1
  · have hne : (∑ m ∈ Finset.range (n + 1), S Lf k m * 2⁻¹ ^ m) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun m _ => ENNReal.mul_ne_top (S_ne_top Lf k m)
        (ENNReal.pow_ne_top (by simp))
    refine (ENNReal.toReal_mono hne h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_sum (fun m _ => ENNReal.mul_ne_top (S_ne_top Lf k m)
        (ENNReal.pow_ne_top (by simp)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp
  · intro m hm
    rw [S_zero_of_gt Lf n hell k m (by simpa [Nat.lt_succ_iff] using hm), zero_mul]

theorem c_n (j : ℕ) : c (Lf j) n = 1 := by
  unfold c
  have : ∀ i, (if ell (Lf j) i ≤ n then (1:ℝ) else 0) = 1 := fun i => if_pos (hell j i)
  simp_rw [this, mul_one]; exact (layer_decomposition (Lf j)).2.1

theorem E_eq (k : ℕ) : E Lf n k = (2⁻¹ : ℝ) ^ n +
    ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range k, c (Lf j) r := by
  unfold E
  rw [abel, cum_real]
  have : ∏ j ∈ Finset.range k, c (Lf j) n = 1 :=
    Finset.prod_eq_one fun j _ => c_n Lf n hell j
  rw [this, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cum_real]

end Real

end Joint


section LP
variable [Group G]

theorem mass_le_one (p : PMF G) (g : G) : mass p g ≤ 1 := by
  unfold mass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one g)

theorem mass_nonneg (p : PMF G) (g : G) : 0 ≤ mass p g := ENNReal.toReal_nonneg

theorem lp_bdd (p : PMF G) : BddAbove (Set.range (mass p)) :=
  ⟨1, by rintro _ ⟨g, rfl⟩; exact mass_le_one p g⟩

theorem le_lp (p : PMF G) (g : G) : mass p g ≤ largestPoint (mass p) :=
  le_csSup (lp_bdd p) ⟨g, rfl⟩

theorem lp_le (p : PMF G) (B : ℝ) (h : ∀ g, mass p g ≤ B) : largestPoint (mass p) ≤ B :=
  csSup_le ⟨mass p 1, 1, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact h g)

theorem lp_pos (p : PMF G) : 0 < largestPoint (mass p) := by
  obtain ⟨g, hg⟩ := p.support_nonempty
  have h1 : 0 < mass p g := by
    unfold mass
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hg) (PMF.apply_ne_top _ _)
  exact h1.trans_le (le_lp p g)

end LP

section Scale
variable [Group G] (L : LayerData G)

noncomputable def sm (r : ℕ) : ℝ := ∑ i, if ell L i = r then L.weight i else 0

theorem scaleMass_eq (r : Fin (L.length + 1)) : L.scaleMass r = sm L r.val := rfl

theorem sm_nonneg (r : ℕ) : 0 ≤ sm L r :=
  Finset.sum_nonneg fun i _ => by split_ifs; exact (layer_decomposition L).1 i; exact le_refl _

theorem ell_le_length (i : Fin L.length) : ell L i ≤ L.length := by
  unfold ell
  rw [Nat.log2_eq_log_two]
  have := Nat.log_le_self 2 (i.val + 1)
  have := i.2
  omega

theorem c_bounds (r : ℕ) : 0 ≤ c L r ∧ c L r ≤ 1 := by
  have hw := (layer_decomposition L).1
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by split_ifs <;> norm_num)
  · rw [← (layer_decomposition L).2.1]
    exact Finset.sum_le_sum fun i _ => by
      have := hw i
      split_ifs <;> nlinarith

variable (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

theorem sm_zero_of_gt (r : ℕ) (hr : n < r) : sm L r = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [if_neg]; have := hell i; omega

theorem sum_sm_mul (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (n + 1), sm L r * f r = ∑ i, L.weight i * f (ell L i) := by
  unfold sm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (ell L i)]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · intro h; exfalso; apply h; simp only [Finset.mem_range]; have := hell i; omega

theorem sum_sm : ∑ r ∈ Finset.range (n + 1), sm L r = 1 := by
  have := sum_sm_mul L n hell (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; exact (layer_decomposition L).2.1

theorem sum_ext' (F : ℝ → ℕ → ℝ) (hF : ∀ r, F 0 r = 0) :
    ∑ r : Fin (L.length + 1), F (sm L r.val) r.val =
      ∑ r ∈ Finset.range (n + 1), F (sm L r) r := by
  rw [Fin.sum_univ_eq_sum_range (fun r => F (sm L r) r) (L.length + 1)]
  have hz : ∀ r, min n L.length < r → F (sm L r) r = 0 := by
    intro r hr
    have : sm L r = 0 := Finset.sum_eq_zero fun i _ => by
      rw [if_neg]; have := hell i; have := ell_le_length L i; omega
    rw [this, hF]
  have key : ∀ a, min n L.length + 1 ≤ a →
      ∑ r ∈ Finset.range a, F (sm L r) r =
        ∑ r ∈ Finset.range (min n L.length + 1), F (sm L r) r := by
    intro a ha
    symm
    apply Finset.sum_subset
    · intro r; simp only [Finset.mem_range]; omega
    · intro r _ hr
      simp only [Finset.mem_range] at hr
      exact hz r (by omega)
  rw [key (L.length + 1) (by omega), key (n + 1) (by omega)]

end Scale

section Final
variable [Group G]

theorem exp_key (n : ℕ) (rate cc : ℝ) (h0 : 0 ≤ cc) (h1 : cc ≤ 1) :
    Real.exp (rate * (cc - 1)) ≤
      Real.exp (max ((n : ℝ) * Real.log 2 - rate) 0) * (2 : ℝ) ^ (-((n : ℝ) * (1 - cc))) := by
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_total 0 ((n : ℝ) * Real.log 2 - rate) with hA | hA
  · rw [max_eq_left hA]; nlinarith
  · rw [max_eq_right hA]; nlinarith

theorem negMulLog_eq (x : ℝ) : -(x * Real.logb 2 x) = Real.negMulLog x / Real.log 2 := by
  unfold Real.negMulLog Real.logb; ring

theorem entropy_eq' {ι : Type} [Fintype ι] (f : ι → ℝ) :
    FuchsVdGraaf.entropy f = ∑ x, Real.negMulLog (f x) / Real.log 2 := by
  unfold FuchsVdGraaf.entropy
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => negMulLog_eq _

variable (Lf : ℕ → LayerData G) (k n : ℕ) (hk : 1 ≤ k) (hn : 0 < n)
  (hell : ∀ j i, ell (Lf j) i ≤ n)
include hk hell

noncomputable def cbar (r : ℕ) : ℝ := (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, c (Lf j) r

noncomputable def smbar (r : ℕ) : ℝ := (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, sm (Lf j) r

omit hell in
theorem kpos : (0 : ℝ) < k := by exact_mod_cast hk

theorem smbar_nonneg (r : ℕ) : 0 ≤ smbar Lf k r :=
  mul_nonneg (by have := kpos k hk; positivity) (Finset.sum_nonneg fun j _ => sm_nonneg _ r)

theorem sum_smbar_mul (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (n + 1), smbar Lf k r * f r =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range (n + 1), sm (Lf j) r * f r := by
  unfold smbar
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

theorem sum_smbar : ∑ r ∈ Finset.range (n + 1), smbar Lf k r = 1 := by
  have := sum_smbar_mul Lf k n hk hell (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  simp_rw [sum_sm (Lf _) n (hell _)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have := kpos k hk
  field_simp

noncomputable def Pst : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun r => ENNReal.ofReal (smbar Lf k r.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => smbar_nonneg Lf k n hk hell r.val)]
    rw [Fin.sum_univ_eq_sum_range (fun r => smbar Lf k r) (n + 1), sum_smbar Lf k n hk hell,
      ENNReal.ofReal_one])

theorem mass_Pst (r : Fin (n + 1)) : mass (Pst Lf k n hk hell) r = smbar Lf k r.val := by
  unfold mass Pst
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (smbar_nonneg Lf k n hk hell r.val)]

theorem mean_Pst (f : ℕ → ℝ) :
    mean (Pst Lf k n hk hell) (fun r => f r.val) =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range (n + 1), sm (Lf j) r * f r := by
  unfold mean
  simp_rw [mass_Pst]
  rw [Fin.sum_univ_eq_sum_range (fun r => smbar Lf k r * f r) (n + 1), sum_smbar_mul Lf k n hk hell]

theorem tail_Pst (r : ℕ) :
    mean (Pst Lf k n hk hell) (fun t => if r + 1 ≤ t.val then 1 else 0) = 1 - cbar Lf k r := by
  rw [mean_Pst Lf k n hk hell (fun t => if r + 1 ≤ t then 1 else 0)]
  simp_rw [sum_sm_mul (Lf _) n (hell _)]
  unfold cbar
  have hkk := kpos k hk
  have : ∀ j, ∑ i, (Lf j).weight i * (if r + 1 ≤ ell (Lf j) i then (1:ℝ) else 0) =
      1 - c (Lf j) r := by
    intro j
    rw [eq_sub_iff_add_eq]
    unfold c
    conv_rhs => rw [← (layer_decomposition (Lf j)).2.1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ell (Lf j) i ≤ r
    · rw [if_neg (by omega), if_pos h]; ring
    · rw [if_pos (by omega), if_neg h]; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp

theorem meanval_Pst :
    mean (Pst Lf k n hk hell) (fun t => (t.val : ℝ)) =
      (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (Lf j).scaleMean := by
  rw [mean_Pst Lf k n hk hell (fun t => (t : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold LayerData.scaleMean
  simp_rw [scaleMass_eq]
  rw [sum_ext' (Lf j) n (hell j) (fun x r => x * (r : ℝ)) (fun r => zero_mul _)]

theorem entropy_Pst :
    (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, FuchsVdGraaf.entropy (Lf j).scaleMass ≤
      finiteEntropy (Pst Lf k n hk hell) := by
  have hkk := kpos k hk
  unfold finiteEntropy
  rw [entropy_eq']
  simp_rw [mass_Pst]
  rw [Fin.sum_univ_eq_sum_range (fun r => Real.negMulLog (smbar Lf k r) / Real.log 2) (n + 1)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : ∀ j, FuchsVdGraaf.entropy (Lf j).scaleMass =
      ∑ r ∈ Finset.range (n + 1), Real.negMulLog (sm (Lf j) r) / Real.log 2 := by
    intro j
    rw [entropy_eq']
    simp_rw [scaleMass_eq]
    exact sum_ext' (Lf j) n (hell j) (fun x _ => Real.negMulLog x / Real.log 2)
      (fun r => by simp)
  simp_rw [hj]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.sum_div, mul_div_assoc', div_le_div_iff_of_pos_right hl]
  have hc := Real.concaveOn_negMulLog.le_map_sum (t := Finset.range k)
    (w := fun _ => 1 / (k : ℝ)) (p := fun j => sm (Lf j) r)
    (fun j _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
    (fun j _ => Set.mem_Ici.2 (sm_nonneg _ r))
  simp only [smul_eq_mul] at hc
  unfold smbar
  rw [Finset.mul_sum, Finset.mul_sum]
  exact hc

theorem cbar_bounds (r : ℕ) : 0 ≤ cbar Lf k r ∧ cbar Lf k r ≤ 1 := by
  have hkk := kpos k hk
  unfold cbar
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (c_bounds _ r).1)
  · have : ∑ j ∈ Finset.range k, c (Lf j) r ≤ k := by
      calc ∑ j ∈ Finset.range k, c (Lf j) r ≤ ∑ j ∈ Finset.range k, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (c_bounds _ r).2
        _ = k := by simp
    rw [one_div_mul_eq_div, div_le_one hkk]; exact this

theorem prod_le_exp (r : ℕ) :
    ∏ j ∈ Finset.range k, c (Lf j) r ≤ Real.exp ((k : ℝ) * (cbar Lf k r - 1)) := by
  have hkk := kpos k hk
  calc ∏ j ∈ Finset.range k, c (Lf j) r ≤ ∏ j ∈ Finset.range k, Real.exp (c (Lf j) r - 1) :=
        Finset.prod_le_prod (fun j _ => (c_bounds _ r).1)
          (fun j _ => by have := Real.add_one_le_exp (c (Lf j) r - 1); linarith)
    _ = Real.exp (∑ j ∈ Finset.range k, (c (Lf j) r - 1)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((k : ℝ) * (cbar Lf k r - 1)) := by
        congr 1
        unfold cbar
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        field_simp

include hn in
theorem final_bound :
    E Lf n k ≤ C₀ * Real.exp (max ((n : ℝ) * Real.log 2 - k) 0) *
      (2 : ℝ) ^ (-((1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (Lf j).supportEntropy)) := by
  set Hb := (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (Lf j).supportEntropy with hHb
  set X := Real.exp (max ((n : ℝ) * Real.log 2 - k) 0) with hXdef
  have hkk := kpos k hk
  have hX1 : 1 ≤ X := Real.one_le_exp (le_max_right _ _)
  have hTS := threshold_sum_bound n hn (Pst Lf k n hk hell)
  simp_rw [tail_Pst Lf k n hk hell] at hTS
  have hpow_n : (2⁻¹ : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hterm : ∀ r : ℕ, (2⁻¹ : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range k, c (Lf j) r ≤
      X * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℝ) - (n : ℝ) * (1 - cbar Lf k r))) := by
    intro r
    obtain ⟨hc0, hc1⟩ := cbar_bounds Lf k n hk hell r
    have h1 := (prod_le_exp Lf k n hk hell r).trans (exp_key n k (cbar Lf k r) hc0 hc1)
    have h2 : (2 : ℝ) ^ (-(r : ℝ) - (n : ℝ) * (1 - cbar Lf k r)) =
        (2⁻¹ : ℝ) ^ r * (2 : ℝ) ^ (-((n : ℝ) * (1 - cbar Lf k r))) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg (by norm_num), Real.rpow_natCast,
        inv_pow]
    rw [h2, pow_succ]
    have h3 : 0 ≤ (2⁻¹ : ℝ) ^ r * 2⁻¹ := by positivity
    calc (2⁻¹ : ℝ) ^ r * 2⁻¹ * ∏ j ∈ Finset.range k, c (Lf j) r ≤
        (2⁻¹ : ℝ) ^ r * 2⁻¹ * (X * (2 : ℝ) ^ (-((n : ℝ) * (1 - cbar Lf k r)))) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring
  have hsum : ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range k, c (Lf j) r ≤
      X * ((1 / 2 : ℝ) * ∑ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) * (1 - cbar Lf k r.val))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range (fun r => (2⁻¹ : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range k, c (Lf j) r)]
    exact Finset.sum_le_sum fun r _ => by rw [← mul_assoc]; rw [mul_assoc]; exact hterm r
  have hfirst : (2⁻¹ : ℝ) ^ n ≤ X * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [hpow_n]
    have : 0 ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    nlinarith
  have hent := entropy_Pst Lf k n hk hell
  have hmean := meanval_Pst Lf k n hk hell
  have hls : ∑ j ∈ Finset.range k, (Lf j).supportEntropy ≤
      ∑ j ∈ Finset.range k, (FuchsVdGraaf.entropy (Lf j).scaleMass + (Lf j).scaleMean + 1) :=
    Finset.sum_le_sum fun j _ => layer_scale_entropy (Lf j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hls
  have hHle : Hb - 1 ≤ finiteEntropy (Pst Lf k n hk hell) +
      mean (Pst Lf k n hk hell) (fun t => (t.val : ℝ)) := by
    rw [hmean, hHb]
    have e1 : (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (Lf j).supportEntropy ≤
        (1 / (k : ℝ)) * (∑ j ∈ Finset.range k, FuchsVdGraaf.entropy (Lf j).scaleMass +
          ∑ j ∈ Finset.range k, (Lf j).scaleMean + k) :=
      mul_le_mul_of_nonneg_left hls (by positivity)
    have e2 : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp
    nlinarith
  have hH : (2 : ℝ) ^ (-finiteEntropy (Pst Lf k n hk hell) -
      mean (Pst Lf k n hk hell) (fun t => (t.val : ℝ))) ≤ 2 * (2 : ℝ) ^ (-Hb) := by
    have : (2 : ℝ) * (2 : ℝ) ^ (-Hb) = (2 : ℝ) ^ (1 - Hb) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hk8 : 0 ≤ 8 + 4 * Real.sqrt 2 := by positivity
  have hXpos : 0 ≤ X := by linarith
  rw [E_eq Lf n hell k]
  calc (2⁻¹ : ℝ) ^ n + ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * ∏ j ∈ Finset.range k, c (Lf j) r
      ≤ X * ((2 : ℝ) ^ (-(n : ℝ)) + (1 / 2 : ℝ) *
          ∑ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) * (1 - cbar Lf k r.val))) := by
        rw [mul_add]; linarith
    _ ≤ X * ((8 + 4 * Real.sqrt 2) * (2 * (2 : ℝ) ^ (-Hb))) := by
        apply mul_le_mul_of_nonneg_left _ hXpos
        refine hTS.trans ?_
        exact mul_le_mul_of_nonneg_left hH hk8
    _ = C₀ * X * (2 : ℝ) ^ (-Hb) := by unfold C₀; ring

end Final

section MK
variable [Group G]

theorem mk_entropy (Q : PMF G) (hQ : Q.support.Finite) :
    (mkLayer Q hQ).supportEntropy = supportedEntropy Q hQ := by
  unfold LayerData.supportEntropy supportedEntropy FuchsVdGraaf.entropy
  letI := hQ.fintype
  congr 1
  have hb : Function.Bijective (fun i : Fin hQ.toFinset.card =>
      (⟨pt Q hQ i, (pt_covers Q hQ _).2 ⟨i, rfl⟩⟩ : Q.support)) := by
    constructor
    · intro i j h
      have h' := congrArg (fun x : Q.support => (x : G)) h
      simp only at h'
      exact pt_injective Q hQ h'
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (pt_covers Q hQ g).1 hg
      exact ⟨i, Subtype.ext hi⟩
  exact hb.sum_comp (fun g : Q.support => mass Q g.val * Real.logb 2 (mass Q g.val))

theorem Cseq_foldl : ∀ (k : ℕ) (Q : Fin k → PMF G) (A : ℕ → PMF G),
    (∀ j (h : j < k), A j = Q ⟨j, h⟩) →
    (List.ofFn Q).foldl convolution (PMF.pure 1) = Cseq A k := by
  intro k
  induction k with
  | zero => intro Q A _; simp [Cseq]
  | succ k ih =>
    intro Q A hA
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat,
      ih (fun i => Q i.castSucc) A (fun j h => by rw [hA j (by omega)]; rfl), Cseq,
      hA k (by omega)]
    rfl

end MK

end CZ_T11

open CZ_T11 in
theorem solution {G : Type} [Group G] (k : ℕ) (hk : 1 ≤ k)
    (Q : Fin k → PMF G) (hQ : ∀ i, (Q i).support.Finite)
    (hs : 2 ≤ Finset.univ.sup fun i => (hQ i).toFinset.card) :
    let P : PMF G := (List.ofFn Q).foldl convolution (PMF.pure 1)
    let s : ℕ := Finset.univ.sup fun i => (hQ i).toFinset.card
    let n : ℕ := Nat.log2 s
    let H : ℝ := (1 / (k : ℝ)) * ∑ i, supportedEntropy (Q i) (hQ i)
    largestPoint (mass P) ≤
        C₀ * Real.exp (max ((n : ℝ) * Real.log 2 - k) 0) * (2 : ℝ) ^ (-H) ∧
      (Nat.ceil ((n : ℝ) * Real.log 2) ≤ k →
        H - c₀ ≤ -logTwo (largestPoint (mass P))) := by
  intro P s n H
  have hpure : (PMF.pure (1 : G)).support.Finite := by
    rw [PMF.support_pure]; exact Set.finite_singleton 1
  let Lf : ℕ → LayerData G := fun j =>
    if h : j < k then mkLayer (Q ⟨j, h⟩) (hQ ⟨j, h⟩) else mkLayer (PMF.pure 1) hpure
  have hLf : ∀ j (h : j < k), Lf j = mkLayer (Q ⟨j, h⟩) (hQ ⟨j, h⟩) := fun j h => dif_pos h
  have hs' : 2 ≤ s := hs
  have hlen : ∀ j, (Lf j).length ≤ s := by
    intro j
    by_cases h : j < k
    · rw [hLf j h]
      exact Finset.le_sup (f := fun i : Fin k => (hQ i).toFinset.card)
        (Finset.mem_univ (⟨j, h⟩ : Fin k))
    · have e : Lf j = mkLayer (PMF.pure 1) hpure := dif_neg h
      rw [e]
      show hpure.toFinset.card ≤ s
      have e2 : hpure.toFinset = {1} := by ext g; simp [PMF.support_pure]
      have : hpure.toFinset.card = 1 := by rw [e2, Finset.card_singleton]
      omega
  have hell : ∀ j i, ell (Lf j) i ≤ n := by
    intro j i
    unfold ell
    show Nat.log2 (i.val + 1) ≤ Nat.log2 s
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    apply Nat.log_mono_right
    have := i.2; have := hlen j; omega
  have hn : 0 < n := by
    show 0 < Nat.log2 s
    rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by norm_num) hs'
  have hP : P = Cseq (fun j => (Lf j).Q) k :=
    Cseq_foldl k Q _ (fun j h => by rw [hLf j h]; rfl)
  have hH : H = (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (Lf j).supportEntropy := by
    show (1 / (k : ℝ)) * ∑ i, supportedEntropy (Q i) (hQ i) = _
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => (Lf j).supportEntropy)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hLf i.val i.2, mk_entropy]
  have hmain : largestPoint (mass P) ≤
      C₀ * Real.exp (max ((n : ℝ) * Real.log 2 - k) 0) * (2 : ℝ) ^ (-H) := by
    rw [hP, hH]
    exact (lp_le _ _ (mass_cp_le Lf n hell k)).trans (final_bound Lf k n hk hn hell)
  refine ⟨hmain, fun hceil => ?_⟩
  have hle : (n : ℝ) * Real.log 2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hX : max ((n : ℝ) * Real.log 2 - k) 0 = 0 := max_eq_right (by linarith)
  rw [hX, Real.exp_zero, mul_one] at hmain
  have hpos := lp_pos P
  have hC : 0 < C₀ := by unfold C₀; positivity
  have h1 : logTwo (largestPoint (mass P)) ≤ logTwo (C₀ * (2 : ℝ) ^ (-H)) :=
    Real.logb_le_logb_of_le (by norm_num) hpos hmain
  unfold c₀
  simp only [logTwo] at h1 ⊢
  rw [Real.logb_mul hC.ne' (by positivity), Real.logb_rpow two_pos (by norm_num)] at h1
  linarith
