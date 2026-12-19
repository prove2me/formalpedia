-- Prove2me | solution 1 for ProperEqExtensive.PLS.plsalg_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:36:46.485089+00:00
-- url     : https://prove2.me/submissions/2035170e-6a9e-4028-b9b3-c0326ad238ca

import Mathlib
import Theorems.hex_83.hex_94.Thm_ProperEqExtensive_Sec5_hybrid_potential_identity
import Definitions.hex_08.hex_e2.Def_ProperEqExtensive_PLSAlg
import Definitions.hex_db.hex_3e.Def_ProperEqExtensive_P54A
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec
import Theorems.hex_06.hex_d7.Thm_ProperEqExtensive_Sec5_planMixture_threshold

-- ===== Alg =====

namespace ProperEqExtensive.PLSA
open ProperEqExtensive

theorem lprodR {M : Type} [CommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).prod = ∏ j : Fin n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]; simp

theorem lprodF {M : Type} [CommMonoid M] (n : ℕ) (g : ℕ → M) (p : ℕ → Bool) :
    (((List.range n).filter p).map g).prod = ∏ j : Fin n, if p j then g j else 1 := by
  rw [← lprodR n (fun j => if p j then g j else 1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih,
      List.map_append, List.prod_append]
    cases h : p n <;> simp [h]

theorem num_mul_of_dvd (q : ℚ) (D : ℕ) (h : q.den ∣ D) : (((D : ℚ) * q).num : ℚ) = D * q := by
  obtain ⟨c, rfl⟩ := h
  have : ((q.den * c : ℕ) : ℚ) * q = ((c * q.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [this, Rat.num_intCast]

/-- the parsed game has `Γ.n` players. -/
theorem nP_gImg (Γ : EFG) : nP (gImg Γ) = Γ.n := by simp [nP, gImg]

theorem mOf_gImg (Γ : EFG) (i : Fin Γ.n) : mOf (gImg Γ) i = (Γ.T i).m := by
  simp [mOf, gImg, pdImg, List.getD_eq_getElem?_getD]

theorem zq_gImg (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (ht : t ∈ Γ.terms) (k : Fin Γ.n) :
    (zq (gImg Γ) (tImg Γ t) k : ℚ) = (Qd (gImg Γ) : ℚ) * t.pay k := by
  have hq : (tImg Γ t).1.getD k 0 = t.pay k := by simp [tImg, List.getD_eq_getElem?_getD]
  unfold zq; rw [hq]
  apply num_mul_of_dvd
  unfold Qd
  refine dvd_trans ?_ (List.dvd_prod (List.mem_map.2 ⟨tImg Γ t, ?_, rfl⟩))
  · exact List.dvd_prod (List.mem_map.2 ⟨t.pay k, by simp [tImg], rfl⟩)
  · exact List.mem_map.2 ⟨t, ht, rfl⟩

def lprof (Γ : EFG) (X : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn (X i)

theorem lprof_get (Γ : EFG) (X : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (t : EFGTerm Γ.n Γ.T)
    (j : Fin Γ.n) :
    ((lprof Γ X).getD j []).getD ((tImg Γ t).2.getD j 0) 0 = X j (t.seq j) := by
  simp [lprof, tImg, List.getD_eq_getElem?_getD]

theorem Ut_eq (Γ : EFG) (X : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (k : Fin Γ.n) :
    (Ut (gImg Γ) (lprof Γ X) k : ℝ) =
      (Qd (gImg Γ) : ℝ) * Γ.U k (fun j τ => (X j τ : ℝ)) := by
  unfold Ut EFG.U
  rw [nP_gImg, show (gImg Γ).2 = Γ.terms.map (tImg Γ) from rfl, List.map_map]
  rw [← List.sum_map_mul_left]
  have : ∀ (l : List (EFGTerm Γ.n Γ.T)), (∀ t ∈ l, t ∈ Γ.terms) →
      (((l.map (fun t => zq (gImg Γ) (tImg Γ t) k *
        ((List.range Γ.n).map fun j => ((((lprof Γ X).getD j []).getD
          ((tImg Γ t).2.getD j 0) 0 : ℕ) : ℤ)).prod)).sum : ℤ) : ℝ) =
      (l.map fun t => (Qd (gImg Γ) : ℝ) * ((t.pay k : ℝ) * ∏ j, ((X j (t.seq j) : ℕ) : ℝ))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
      congr 1
      rw [lprodR, Int.cast_mul, Int.cast_prod]
      have h1 : ((zq (gImg Γ) (tImg Γ t) k : ℤ) : ℝ) = (((zq (gImg Γ) (tImg Γ t) k : ℚ)) : ℝ) := by
        push_cast; rfl
      rw [h1, zq_gImg Γ t (hl t List.mem_cons_self) k]
      push_cast
      rw [mul_assoc]; congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [lprof_get]
  exact this Γ.terms (fun t ht => ht)

theorem prod_erase_ite {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∏ j : Fin n, if ((j : ℕ) != (i : ℕ)) = true then f j else 1) = ∏ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp [Fin.val_eq_val, and_comm]

theorem uvt_eq (Γ : EFG) (X : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (i : Fin Γ.n)
    (σ : Fin (Γ.T i).m) :
    (((uvt (gImg Γ) (lprof Γ X) i).getD σ 0 : ℚ) : ℝ) =
      (Qd (gImg Γ) : ℝ) * Γ.uvec i (fun j τ => (X j τ : ℝ)) σ := by
  have hσ : (σ : ℕ) < mOf (gImg Γ) i := by rw [mOf_gImg]; exact σ.2
  unfold uvt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hσ]
  simp only [Option.map_some, Option.getD_some]
  unfold EFG.uvec
  rw [nP_gImg, show (gImg Γ).2 = Γ.terms.map (tImg Γ) from rfl, List.filter_map, List.map_map]
  have hf : (Γ.terms.filter ((fun t => t.2.getD (i : ℕ) 0 == (σ : ℕ)) ∘ tImg Γ)) =
      Γ.terms.filter (fun t => decide (t.seq i = σ)) := by
    apply List.filter_congr; intro t _
    simp only [Function.comp, tImg, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [Fin.ext_iff]
    exact beq_eq_decide _ _
  rw [hf, ← List.sum_map_mul_left]
  have : ∀ (l : List (EFGTerm Γ.n Γ.T)), (∀ t ∈ l, t ∈ Γ.terms) →
      ((((l.map (fun t => zq (gImg Γ) (tImg Γ t) i *
        (((List.range Γ.n).filter (· != (i : ℕ))).map fun j => ((((lprof Γ X).getD j []).getD
          ((tImg Γ t).2.getD j 0) 0 : ℕ) : ℤ)).prod)).sum : ℤ) : ℚ) : ℝ) =
      (l.map fun t => (Qd (gImg Γ) : ℝ) * ((t.pay i : ℝ) *
        ∏ j ∈ Finset.univ.erase i, ((X j (t.seq j) : ℕ) : ℝ))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Rat.cast_add]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))]
      congr 1
      rw [lprodF, Int.cast_mul, Rat.cast_mul, zq_gImg Γ t (hl t List.mem_cons_self) i]
      push_cast
      rw [mul_assoc]; congr 2
      rw [← prod_erase_ite]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · exact_mod_cast lprof_get Γ X t j
      · simp
  exact this _ (fun t ht => (List.mem_filter.1 ht).1)

/-! ### the hybrid-sum bound -/

theorem lprod_le (n : ℕ) (a b : ℕ → ℕ) (h : ∀ j, j < n → a j ≤ b j) :
    ((List.range n).map a).prod ≤ ((List.range n).map b).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul (ih fun j hj => h j (by omega)) (h n (by omega))

theorem zq_abs_le (G : GD) (t : TMr) (k : ℕ) :
    |zq G t k| ≤ ((t.1.map (fun q => ((Qd G : ℚ) * q).num.natAbs)).sum : ℤ) := by
  unfold zq
  rw [Int.abs_eq_natAbs]
  norm_cast
  rcases lt_or_ge k t.1.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩)
  · rw [List.getD_eq_default _ _ hk]; simp

theorem Ut_abs_le (G : GD) (Y : List (List ℕ))
    (hY : ∀ j τ, j < nP G → (Y.getD j []).getD τ 0 ≤ Ei G j) (k : ℕ) :
    |Ut G Y k| ≤ (Pt G : ℤ) * prodE G := by
  unfold Ut Pt
  have hP : ∀ t : TMr, (((List.range (nP G)).map fun j =>
      ((((Y.getD j []).getD (t.2.getD j 0) 0 : ℕ) : ℤ))).prod) =
      ((((List.range (nP G)).map fun j => (Y.getD j []).getD (t.2.getD j 0) 0).prod : ℕ) : ℤ) := by
    intro t; rw [Nat.cast_list_prod, List.map_map]; rfl
  have hle : ∀ t : TMr, ((List.range (nP G)).map fun j => (Y.getD j []).getD (t.2.getD j 0) 0).prod
      ≤ prodE G := fun t => lprod_le _ _ _ (fun j hj => hY j _ hj)
  have ha : ∀ t : TMr, |zq G t k * ((List.range (nP G)).map fun j =>
      ((((Y.getD j []).getD (t.2.getD j 0) 0 : ℕ) : ℤ))).prod| ≤
      (((t.1.map (fun q => ((Qd G : ℚ) * q).num.natAbs)).sum : ℕ) : ℤ) * prodE G := by
    intro t
    rw [abs_mul, hP t, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact mul_le_mul (zq_abs_le G t k) (by exact_mod_cast hle t) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  generalize G.2 = L
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (ha t) ih
      _ = _ := by push_cast; ring

theorem lsum_abs_le (l : List ℕ) (f : ℕ → ℤ) (B : ℤ) (h : ∀ k ∈ l, |f k| ≤ B) :
    |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ B + l.length * B := add_le_add (h a List.mem_cons_self) this
      _ = _ := by push_cast; ring

theorem hyb_get (G : GD) (X X0 : List (List ℕ)) (r j : ℕ) (hj : j < nP G) :
    (hyb G X X0 r).getD j [] = if j < r then X.getD j [] else X0.getD j [] := by
  unfold hyb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem hsum_bound (G : GD) (X X0 : List (List ℕ))
    (hX : ∀ j τ, j < nP G → (X.getD j []).getD τ 0 ≤ Ei G j)
    (hX0 : ∀ j τ, j < nP G → (X0.getD j []).getD τ 0 ≤ Ei G j) :
    |((List.range (nP G)).map fun k =>
        Ut G (hyb G X X0 (k + 1)) k - Ut G (hyb G X X0 k) k).sum| < (Cst G : ℤ) := by
  have hb : ∀ r, ∀ j τ, j < nP G → ((hyb G X X0 r).getD j []).getD τ 0 ≤ Ei G j := by
    intro r j τ hj
    rw [hyb_get G X X0 r j hj]
    split_ifs
    · exact hX j τ hj
    · exact hX0 j τ hj
  have h := lsum_abs_le (List.range (nP G)) (fun k =>
      Ut G (hyb G X X0 (k + 1)) k - Ut G (hyb G X X0 k) k) (2 * ((Pt G : ℤ) * prodE G))
    (fun k _ => by
      calc _ ≤ _ := abs_sub _ _
        _ ≤ _ := add_le_add (Ut_abs_le G _ (hb _) k) (Ut_abs_le G _ (hb _) k)
        _ = _ := by ring)
  rw [List.length_range] at h
  unfold Cst; push_cast
  linarith

/-! ### the integer hybrid potential -/

theorem lsumR {M : Type} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ j : Fin n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

/-- the hybrid of two natural profiles. -/
def hybF (Γ : EFG) (X X0 : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (r : ℕ) :
    ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ := fun j => if (j : ℕ) < r then X j else X0 j

theorem hyb_lprof (Γ : EFG) (X X0 : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (r : ℕ) :
    hyb (gImg Γ) (lprof Γ X) (lprof Γ X0) r = lprof Γ (hybF Γ X X0 r) := by
  apply List.ext_getElem
  · simp [hyb, lprof, nP_gImg]
  · intro j h1 h2
    have hj : j < Γ.n := by simpa [lprof] using h2
    simp only [hyb, lprof, List.getElem_map, List.getElem_range, List.getElem_ofFn, hybF]
    split_ifs <;> simp [List.getD_eq_getElem?_getD, hj]

def Realizes (Γ : EFG) (c : Fin Γ.n → ℝ) (X : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) : Prop :=
  ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s ∈ (Γ.T j).pure, w s = c j ∧
    ∀ τ, (X j τ : ℝ) = ∑ s ∈ (Γ.T j).pure, w s * s τ

theorem hybrid_potential (Γ : EFG) (hΓ : Γ.IsPotential) (c : Fin Γ.n → ℝ)
    (X X' X0 : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ)
    (hX : Realizes Γ c X) (hX' : Realizes Γ c X') (hX0 : Realizes Γ c X0) (i : Fin Γ.n)
    (hne : ∀ j, j ≠ i → X' j = X j) :
    ((List.range (nP (gImg Γ))).map fun k =>
        Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ X') (lprof Γ X0) (k + 1)) k -
          Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ X') (lprof Γ X0) k) k).sum -
      ((List.range (nP (gImg Γ))).map fun k =>
        Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ X) (lprof Γ X0) (k + 1)) k -
          Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ X) (lprof Γ X0) k) k).sum =
      Ut (gImg Γ) (lprof Γ X') i - Ut (gImg Γ) (lprof Γ X) i := by
  apply Int.cast_injective (α := ℝ)
  simp only [hyb_lprof, nP_gImg, lsumR, Int.cast_sub, Int.cast_sum]
  have cU : ∀ (Y : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (k : Fin Γ.n),
      (Ut (gImg Γ) (lprof Γ Y) (k : ℕ) : ℝ) = (Qd (gImg Γ) : ℝ) * Γ.U k (fun j τ => (Y j τ : ℝ)) :=
    Ut_eq Γ
  simp only [cU]
  have hc : ∀ (Y : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ) (r : ℕ),
      (fun (j : Fin Γ.n) τ => ((hybF Γ Y X0 r j τ : ℕ) : ℝ)) =
        fun (j : Fin Γ.n) => if (j : ℕ) < r then (fun τ => (Y j τ : ℝ)) else (fun τ => (X0 j τ : ℝ)) := by
    intro Y r; funext j; unfold hybF; split_ifs <;> rfl
  simp only [hc]
  have rz : ∀ Y, Realizes Γ c Y → ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, (Y j τ : ℝ) = ∑ s ∈ (Γ.T j).pure, w s * s τ := by
    intro Y hY j; obtain ⟨w, -, h1, h2⟩ := hY j; exact ⟨w, h1, h2⟩
  have key := Sec5.hybrid_potential_identity Γ hΓ c (fun j τ => (X j τ : ℝ))
    (fun j τ => (X' j τ : ℝ)) (fun j τ => (X0 j τ : ℝ)) (rz X hX) (rz X' hX') (rz X0 hX0) i
    (fun j hj => by simp only [hne j hj])
  rw [← mul_sub, ← key, mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_sub]

end ProperEqExtensive.PLSA


-- ===== Good =====

namespace ProperEqExtensive.PLSA

open ProperEqExtensive L41a

/-- Lemma 4.1 data of a decision problem with a rational utility vector. -/
def dataT (T : TFDP) (u : Fin T.m → ℚ) : Data :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => decN (T.dec σ)),
    List.ofFn u)

/-- the plan row `σ` of the good vertex as a real vector. -/
def planVec (T : TFDP) (u : Fin T.m → ℚ) (σ : Fin T.m) : Fin T.m → ℝ :=
  fun τ => if planBit (dataT T u) σ τ then 1 else 0

theorem good_rank (T : TFDP) (u : Fin T.m → ℚ) :
    (∀ σ : Fin T.m, kk (dataT T u) σ < T.m) ∧
    (∀ σ σ' : Fin T.m, kk (dataT T u) σ = kk (dataT T u) σ' → σ = σ') ∧
    (∀ σ σ' : Fin T.m, T.ustar (fun τ => (u τ : ℝ)) σ < T.ustar (fun τ => (u τ : ℝ)) σ' →
      kk (dataT T u) σ' < kk (dataT T u) σ) := by
  have hk : ∀ σ : Fin T.m, kk (dataT T u) σ =
      l41a_kk (ALG.alg_T' T) (T.ustar (ratVec u)) σ := fun σ => ALG.alg_kk T u σ
  refine ⟨fun σ => ?_, fun σ σ' h => ?_, fun σ σ' h => ?_⟩
  · rw [hk]; exact l41a_kk_lt_m (ALG.alg_T' T) _ σ
  · rw [hk, hk] at h; exact l41a_kk_inj (ALG.alg_T' T) _ h
  · rw [hk, hk]; exact l41a_kk_lt (ALG.alg_T' T) _ (Or.inl h)

section good
variable (T : TFDP) (u : Fin T.m → ℚ) (σ : Fin T.m)

/-- `τ` lies on the plan: every non-root ancestor action of `τ` is the chosen one. -/
def Cond (τ : Fin T.m) : Prop :=
  ∀ i : Fin T.m, T.Anc i τ → ∀ j, T.dec i = some j → ALG.alg_c T σ (ALG.alg_bF T u T.m) j = i

theorem z_cases (τ : Fin T.m) :
    (l41a_x T (ALG.alg_c T σ (ALG.alg_bF T u T.m)) 0 τ = 1 ∧ Cond T u σ τ) ∨
    (l41a_x T (ALG.alg_c T σ (ALG.alg_bF T u T.m)) 0 τ = 0 ∧ ¬ Cond T u σ τ) := by
  match h : T.dec τ with
  | none =>
    left
    refine ⟨l41a_x_none T _ 0 h, fun i hi j hj => ?_⟩
    have hr : τ = T.root := (T.dec_eq_none_iff τ).1 h
    rw [hr] at hi
    have := l41a_anc_root' T hi
    rw [this, (T.dec_eq_none_iff _).2 rfl] at hj; cases hj
  | some j =>
    rw [l41a_x_some T _ 0 h]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have ih := z_cases (T.parent j)
    have hc : Cond T u σ τ ↔
        (τ = ALG.alg_c T σ (ALG.alg_bF T u T.m) j ∧ Cond T u σ (T.parent j)) := by
      constructor
      · intro hC
        refine ⟨(hC τ Relation.ReflTransGen.refl j h).symm, fun i hi j' hj' => hC i ?_ j' hj'⟩
        exact (l41a_anc_child T h).2 (Or.inr hi)
      · rintro ⟨h1, h2⟩ i hi j' hj'
        rcases (l41a_anc_child T h).1 hi with rfl | hi'
        · rw [h] at hj'; cases hj'; exact h1.symm
        · exact h2 i hi' j' hj'
    by_cases h1 : τ = ALG.alg_c T σ (ALG.alg_bF T u T.m) j
    · rw [if_pos h1]
      rcases ih with ⟨e, c⟩ | ⟨e, c⟩
      · exact Or.inl ⟨e, hc.2 ⟨h1, c⟩⟩
      · exact Or.inr ⟨e, fun hC => c (hc.1 hC).2⟩
    · rw [if_neg h1]
      exact Or.inr ⟨rfl, fun hC => h1 (hc.1 hC).1⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem anc_T (τ i : Fin T.m) : anc (dataT T u) τ i = true ↔ T.Anc i τ :=
  ALG.alg_anc T u τ i

theorem M_T : M (dataT T u) = T.m := ALG.alg_M T u

theorem decOf_T (i : Fin T.m) : decOf (dataT T u) i = ALG.decN (T.dec i) :=
  ALG.alg_decOf T u i i.2

theorem bestF_T (j : Fin T.k) : bestF (dataT T u) j = ALG.alg_bF T u T.m j :=
  ALG.alg_bestF T u j

theorem onPath_iff (j : Fin T.k) :
    onPath (dataT T u) σ j = true ↔ ∃ a ∈ T.acts j, T.Anc a σ := by
  unfold onPath
  have hK : K (dataT T u) = T.k := by simp [K, dataT]
  have hA : (actsL (dataT T u)).getD j [] =
      (List.range (M (dataT T u))).filter (fun a => decOf (dataT T u) a == j + 1) := by
    unfold actsL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hK]; exact j.2)]
    rfl
  rw [hA, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hanc⟩
    rw [List.mem_filter, List.mem_range, M_T] at ha
    refine ⟨⟨a, ha.1⟩, ?_, (anc_T T u σ ⟨a, ha.1⟩).1 hanc⟩
    rw [l41a_mem_acts]
    have := ha.2
    rw [decOf_T T u ⟨a, ha.1⟩] at this
    revert this
    cases T.dec ⟨a, ha.1⟩ with
    | none => simp [ALG.decN]
    | some j' => simp [ALG.decN, Fin.ext_iff]
  · rintro ⟨a, ha, hanc⟩
    refine ⟨a, ?_, (anc_T T u σ a).2 hanc⟩
    rw [List.mem_filter, List.mem_range, M_T]
    refine ⟨a.2, ?_⟩
    rw [decOf_T T u a, (l41a_mem_acts T).1 ha]
    simp [ALG.decN]

theorem cc_iff (j : Fin T.k) (i : Fin T.m) (hi : T.dec i = some j) :
    ALG.alg_c T σ (ALG.alg_bF T u T.m) j = i ↔
      T.Anc i σ ∨ (¬ (∃ a ∈ T.acts j, T.Anc a σ) ∧ ALG.alg_bF T u T.m j = i) := by
  have hia : i ∈ T.acts j := (l41a_mem_acts T).2 hi
  unfold ALG.alg_c
  split_ifs with hex
  · constructor
    · intro he; left; rw [← he]; exact hex.choose_spec.2
    · rintro (hA | ⟨hn, _⟩)
      · exact l41a_act_unique T hex.choose_spec.1 hia hex.choose_spec.2 hA
      · exact absurd hex hn
  · constructor
    · intro he; exact Or.inr ⟨hex, he⟩
    · rintro (hA | ⟨_, he⟩)
      · exact absurd ⟨i, hia, hA⟩ hex
      · exact he

theorem planBit_iff (τ : Fin T.m) : planBit (dataT T u) σ τ = true ↔ Cond T u σ τ := by
  unfold planBit
  rw [List.all_eq_true, M_T]
  constructor
  · intro H i hi j hj
    have := H i (List.mem_range.2 i.2)
    rw [decOf_T T u i, hj] at this
    simp only [ALG.decN, Nat.add_sub_cancel, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, Bool.and_eq_true, Nat.add_one_ne_zero] at this
    rw [cc_iff T u σ j i hj]
    have hiτ : anc (dataT T u) τ i = true := (anc_T T u τ i).2 hi
    rcases this with ((h1 | h1) | h1) | ⟨h1, h2⟩
    · rw [hiτ] at h1; cases h1
    · exact absurd h1 (by simp)
    · exact Or.inl ((anc_T T u σ i).1 h1)
    · refine Or.inr ⟨fun hex => ?_, ?_⟩
      · have := (onPath_iff T u σ j).2 hex
        rw [this] at h1; cases h1
      · rw [bestF_T T u j] at h2; exact Fin.ext h2
  · intro hC i hi
    have hi' := List.mem_range.1 hi
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true]
    by_cases hA : T.Anc ⟨i, hi'⟩ τ
    · have e1 : anc (dataT T u) τ i = true := (anc_T T u τ ⟨i, hi'⟩).2 hA
      cases hd : T.dec ⟨i, hi'⟩ with
      | none =>
        left; left; right
        rw [decOf_T T u ⟨i, hi'⟩, hd]; rfl
      | some j =>
        have hcj := hC ⟨i, hi'⟩ hA j hd
        rw [cc_iff T u σ j ⟨i, hi'⟩ hd] at hcj
        rcases hcj with hσ | ⟨hn, hb⟩
        · left; right; exact (anc_T T u σ ⟨i, hi'⟩).2 hσ
        · right
          rw [decOf_T T u ⟨i, hi'⟩, hd]
          simp only [ALG.decN, Nat.add_sub_cancel]
          refine ⟨?_, ?_⟩
          · cases ho : onPath (dataT T u) σ j
            · rfl
            · exact absurd ((onPath_iff T u σ j).1 ho) hn
          · rw [bestF_T T u j, hb]
    · left; left; left
      cases e : anc (dataT T u) τ i
      · rfl
      · exact absurd ((anc_T T u τ ⟨i, hi'⟩).1 e) hA

theorem planVec_eq : planVec T u σ = l41a_x T (ALG.alg_c T σ (ALG.alg_bF T u T.m)) 0 := by
  funext τ
  unfold planVec
  rcases z_cases T u σ τ with ⟨e, c⟩ | ⟨e, c⟩
  · rw [e, if_pos ((planBit_iff T u σ τ).2 c)]
  · rw [e, if_neg (fun h => c ((planBit_iff T u σ τ).1 h))]

theorem good_plan :
    planVec T u σ ∈ T.pureThrough σ ∧
    ip (fun τ => (u τ : ℝ)) (planVec T u σ) = T.ustar (fun τ => (u τ : ℝ)) σ := by
  classical
  set b := ALG.alg_bF T u T.m with hbdef
  set c := ALG.alg_c T σ b with hcdef
  have hb : ∀ j, b j ∈ T.acts j := fun j => (l41a_mem_acts T).2 (ALG.alg_bF_dec T u T.m j)
  have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a := by
    intro j a ha hA
    have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
    rw [hcdef]; unfold ALG.alg_c
    rw [dif_pos hex]
    exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
  have hcm : ∀ j, c j ∈ T.acts j := by
    intro j
    rw [hcdef]; unfold ALG.alg_c
    split_ifs with h
    · exact h.choose_spec.1
    · exact hb j
  set z := l41a_x T c 0 with hz
  have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
  have hzσ : z σ = 1 := ALG.alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
  have hpv : planVec T u σ = z := planVec_eq T u σ
  rw [hpv]
  refine ⟨?_, ?_⟩
  · unfold TFDP.pureThrough TFDP.pure
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.2 ⟨fun τ => planBit (dataT T u) σ τ,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, hzσ⟩
    · have : T.toReal (fun τ => planBit (dataT T u) σ τ) = z := by
        rw [← hpv]; rfl
      rw [this]; exact hzmem
    · rw [← hpv]; rfl
  · set W := ALG.alg_W T u with hW
    have hbell : ∀ τ, W τ = ratVec u τ +
        ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) := by
      intro τ
      rw [hW]; unfold ALG.alg_W
      rw [ALG.alg_bell T u τ]
      push_cast
      rfl
    have hip := ALG.alg_ip_eq T (ratVec u) W b hbell hzmem
    have hsum : ∑ τ, z τ * ALG.alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), ALG.alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, ALG.alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [ALG.alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : ALG.alg_dl T W b τ = 0 := by
              rw [ALG.alg_dl_some T W b h]
              have hc : c j = b j := by
                rw [hcdef]; unfold ALG.alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    show ip (ratVec u) z = T.ustar (ratVec u) σ
    rw [hip, hsum, ALG.alg_ustar T u σ]

end good

end ProperEqExtensive.PLSA


-- ===== Parse =====

/-! Parsing specification of `parseG` (ported from the decoupled pipeline). -/

namespace ProperEqExtensive.PLSA.PS
open ProperEqExtensive ProperEqExtensive.PLSA
open CoupledMinMaxHardness.Codec

section
variable {β : Type}
theorem tl_iter1 {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[xs.length]
      (acc, xs.flatMap (fun a => true :: enc a) ++ r) = (acc ++ xs.map (fun a => (true, g a)), r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, LinearChoresCLS.Codec.pstep,
      tv, tr, List.headD_cons, List.tail_cons, if_true, hval, hrest]
    rw [ih]; simp

theorem tl_iter2 (val : List Bool → β) (rest : List Bool → List Bool) (n : ℕ)
    (acc : List (Bool × β)) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep (tv val) (tr rest))^[n] (acc, false :: r) =
      (acc ++ List.replicate n (false, val r), false :: r) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [LinearChoresCLS.Codec.pstep, tv, tr, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false]
    rw [ih]; simp [List.replicate_succ]

theorem tl_spec {γ : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : γ → List Bool) (g : γ → β) (hval : ∀ b r, val (enc b ++ r) = g b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List γ) (r : List Bool) :
    tl val rest (ProperEqExtensive.encList enc xs ++ r) = (xs.map g, r) := by
  have hw : ProperEqExtensive.encList enc xs ++ r = xs.flatMap (fun a => true :: enc a) ++ (false :: r) := by
    simp [ProperEqExtensive.encList]
  have hlen : xs.length ≤ (ProperEqExtensive.encList enc xs ++ r).length := by
    rw [hw, List.length_append]
    have : xs.length ≤ (xs.flatMap (fun a => true :: enc a)).length := by
      clear hw
      induction xs with
      | nil => simp
      | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    omega
  obtain ⟨n, hn⟩ : ∃ n, (ProperEqExtensive.encList enc xs ++ r).length = n + xs.length :=
    ⟨(ProperEqExtensive.encList enc xs ++ r).length - xs.length, by omega⟩
  unfold tl LinearChoresCLS.Codec.parseN
  rw [hn, Function.iterate_add_apply, hw, tl_iter1 val rest enc g hval hrest, tl_iter2]
  simp [List.filter_append, List.filter_map, Function.comp_def]
end


def optG : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

theorem optV_spec (o : Option ℕ) (r : List Bool) : optV (ProperEqExtensive.encOptNat o ++ r) = optG o := by
  cases o with
  | none => simp [optV, ProperEqExtensive.encOptNat, optG]
  | some n =>
    simp only [optV, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true, optG]
    rw [show natV (ProperEqExtensive.encNat n ++ r) = n from natV_spec n r]

theorem optR_spec (o : Option ℕ) (r : List Bool) : optR (ProperEqExtensive.encOptNat o ++ r) = r := by
  cases o with
  | none => simp [optR, ProperEqExtensive.encOptNat]
  | some n =>
    simp only [optR, ProperEqExtensive.encOptNat, List.cons_append, List.headD_cons, List.tail_cons,
      if_true]
    exact natR_spec n r


theorem pnatV (n : ℕ) (r : List Bool) : natV (ProperEqExtensive.encNat n ++ r) = n := natV_spec n r
theorem pnatR (n : ℕ) (r : List Bool) : natR (ProperEqExtensive.encNat n ++ r) = r := natR_spec n r

theorem skipT_spec (T : ProperEqExtensive.TFDP) (r : List Bool) : skipT (T.enc ++ r) = r := by
  simp only [skipT, ProperEqExtensive.TFDP.enc, List.append_assoc, pnatR,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec]

theorem flat_len_ge {α : Type} (e : α → List Bool) (L : List α) :
    L.length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem flat_len_mem {α : Type} (e : α → List Bool) (L : List α) (a : α) (ha : a ∈ L) :
    (e a).length ≤ (L.flatMap (fun a => true :: e a)).length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

theorem tm_le_enc (T : ProperEqExtensive.TFDP) : T.m ≤ T.enc.length := by
  have h := flat_len_ge ProperEqExtensive.encOptNat
    (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))
  simp only [List.length_ofFn] at h
  simp only [ProperEqExtensive.TFDP.enc, ProperEqExtensive.encList, List.length_append]
  omega

theorem m_le_enc (Γ : ProperEqExtensive.EFG) (i : Fin Γ.n) : (Γ.T i).m ≤ Γ.enc.length := by
  have h1 := tm_le_enc (Γ.T i)
  have h2 := flat_len_mem id (List.ofFn fun i => (Γ.T i).enc) (Γ.T i).enc
    (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [id] at h2
  simp only [ProperEqExtensive.EFG.enc, ProperEqExtensive.encList, List.length_append, id]
  omega

theorem encList_id_ofFn {n : ℕ} (f : Fin n → ProperEqExtensive.TFDP) :
    ProperEqExtensive.encList id (List.ofFn fun i => (f i).enc) =
      ProperEqExtensive.encList ProperEqExtensive.TFDP.enc (List.ofFn f) := by
  simp [ProperEqExtensive.encList, List.flatMap, List.map_ofFn, Function.comp_def]

theorem pratV (q : ℚ) (r : List Bool) : ratV (ProperEqExtensive.encRat q ++ r) = q := ratV_spec q r
theorem pratR (q : ℚ) (r : List Bool) : ratR (ProperEqExtensive.encRat q ++ r) = r := ratR_spec q r

def tEnc (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : List Bool :=
  encRatVec t.pay ++ encList encNat (List.ofFn fun i => (t.seq i : ℕ))

theorem valT_spec (T : TFDP) (r : List Bool) : valT (T.enc ++ r) = pdImg T := by
  simp only [TFDP.enc, List.append_assoc, valT, vD, vP, vA, pnatR, pnatV,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR,
    tl_spec optV optR ProperEqExtensive.encOptNat optG optV_spec optR_spec,
    List.map_id, List.map_ofFn, pdImg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  congr 1
  funext σ
  simp only [Function.comp]
  cases T.dec σ <;> simp [optG, decN]

theorem valTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    valTm (tEnc Γ t ++ r) = tImg Γ t := by
  simp only [tEnc, encRatVec, List.append_assoc, valTm, vS, vQ,
    tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR, List.map_id, tImg]

theorem skipTm_spec (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (r : List Bool) :
    skipTm (tEnc Γ t ++ r) = r := by
  simp only [tEnc, encRatVec, List.append_assoc, skipTm, vS, vQ,
    tl_spec ratV ratR ProperEqExtensive.encRat id pratV pratR,
    tl_spec natV natR ProperEqExtensive.encNat id pnatV pnatR]

theorem pPl_spec (Γ : EFG) (r : List Bool) :
    pPl (Γ.enc ++ r) = (List.ofFn (fun i => pdImg (Γ.T i)), encList (tEnc Γ) Γ.terms ++ r) := by
  have h : Γ.enc ++ r = encNat Γ.n ++ (encList TFDP.enc (List.ofFn Γ.T) ++
      (encList (tEnc Γ) Γ.terms ++ r)) := by
    rw [← encList_id_ofFn]; unfold EFG.enc; simp only [List.append_assoc]; rfl
  rw [pPl, h, pnatR, tl_spec valT skipT TFDP.enc pdImg valT_spec skipT_spec, List.map_ofFn]
  rfl

theorem pTm_spec (Γ : EFG) (r : List Bool) : pTm (Γ.enc ++ r) = Γ.terms.map (tImg Γ) := by
  rw [pTm, pPl_spec]
  have := tl_spec valTm skipTm (tEnc Γ) (tImg Γ) (valTm_spec Γ) (skipTm_spec Γ) Γ.terms r
  simp only [this]

theorem clipP_img (T : TFDP) : clipP (pdImg T) = pdImg T := by
  simp only [clipP, pdImg, List.length_ofFn, List.map_ofFn]
  refine Prod.ext (Nat.min_eq_right T.root.2.le) (Prod.ext ?_ ?_)
  · simp only
    congr 1; funext j
    exact Nat.min_eq_right (T.parent j).2.le
  · simp only
    congr 1; funext σ
    simp only [Function.comp]
    apply Nat.min_eq_right
    cases T.dec σ with
    | none => simp [decN]
    | some j => simp [decN]

theorem clipT_img (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (L : ℕ) (hL : Γ.enc.length ≤ L) :
    clipT L (tImg Γ t) = tImg Γ t := by
  simp only [clipT, tImg, List.map_ofFn]
  refine Prod.ext rfl ?_
  simp only
  congr 1; funext l
  simp only [Function.comp]
  exact Nat.min_eq_right (((t.seq l).2.le.trans (m_le_enc Γ l)).trans hL)

end ProperEqExtensive.PLSA.PS

namespace ProperEqExtensive.PLSA
open ProperEqExtensive

theorem parseG_spec (Γ : EFG) (r : List Bool) : parseG (Γ.enc ++ r) = gImg Γ := by
  unfold parseG gImg
  rw [PS.pPl_spec, PS.pTm_spec, List.map_ofFn, List.map_map]
  refine Prod.ext ?_ ?_
  · simp only; congr 1; funext i; exact PS.clipP_img _
  · simp only
    apply List.map_congr_left
    intro t _
    exact PS.clipT_img Γ t _ (by simp)

end ProperEqExtensive.PLSA

namespace ProperEqExtensive.PLSA.PS
open ProperEqExtensive CoupledMinMaxHardness.Codec

def gV (w : List Bool) : BGate :=
  match natV w with
  | 0 => .input (natV (natR w))
  | 1 => .tt
  | 2 => .ff
  | 3 => .and (natV (natR w)) (natV (natR (natR w)))
  | 4 => .or (natV (natR w)) (natV (natR (natR w)))
  | _ => .not (natV (natR w))

def gR (w : List Bool) : List Bool :=
  match natV w with
  | 0 => natR (natR w)
  | 1 => natR w
  | 2 => natR w
  | 3 => natR (natR (natR w))
  | 4 => natR (natR (natR w))
  | _ => natR (natR w)

theorem gV_spec (g : BGate) (r : List Bool) : gV (encBGate g ++ r) = g := by
  cases g <;> simp [encBGate, gV, List.append_assoc, pnatV, pnatR]

theorem gR_spec (g : BGate) (r : List Bool) : gR (encBGate g ++ r) = r := by
  cases g <;> simp [encBGate, gR, List.append_assoc, pnatV, pnatR]

def cV (w : List Bool) : BCircuit :=
  ⟨natV w, (tl gV gR (natR w)).1, (tl natV natR (tl gV gR (natR w)).2).1⟩

def cR (w : List Bool) : List Bool := (tl natV natR (tl gV gR (natR w)).2).2

theorem cV_spec (C : BCircuit) (r : List Bool) : cV (encBCircuit C ++ r) = C := by
  simp only [cV, encBCircuit, List.append_assoc, pnatV, pnatR,
    tl_spec gV gR encBGate id gV_spec gR_spec, tl_spec natV natR encNat id pnatV pnatR,
    List.map_id]

theorem cR_spec (C : BCircuit) (r : List Bool) : cR (encBCircuit C ++ r) = r := by
  simp only [cR, encBCircuit, List.append_assoc, pnatR,
    tl_spec gV gR encBGate id gV_spec gR_spec, tl_spec natV natR encNat id pnatV pnatR]

end ProperEqExtensive.PLSA.PS

namespace ProperEqExtensive.PLSA

theorem inst_inj (n n' : ℕ) (S V S' V' : BCircuit)
    (h : ProperEqExtensive.encNat n ++ encBCircuit S ++ encBCircuit V =
      ProperEqExtensive.encNat n' ++ encBCircuit S' ++ encBCircuit V') :
    n = n' ∧ S = S' ∧ V = V' := by
  have e1 := congrArg CoupledMinMaxHardness.Codec.natV h
  have e2 := congrArg (fun w => PS.cV (CoupledMinMaxHardness.Codec.natR w)) h
  have e3 := congrArg (fun w => PS.cV (PS.cR (CoupledMinMaxHardness.Codec.natR w))) h
  have V0 : V = PS.cV (encBCircuit V ++ []) := (PS.cV_spec V []).symm
  have V0' : V' = PS.cV (encBCircuit V' ++ []) := (PS.cV_spec V' []).symm
  simp only [List.append_assoc, PS.pnatV, PS.pnatR, PS.cV_spec, PS.cR_spec] at e1 e2 e3
  rw [List.append_nil] at V0 V0'
  refine ⟨e1, e2, ?_⟩
  rw [V0, V0']; simpa using e3

end ProperEqExtensive.PLSA


-- ===== Vtx =====

/-! Code-level contracts for the PLS vertex code (proofs of `Solutions/PLS/VtxContracts.lean`). -/

namespace ProperEqExtensive.PLSA

open ProperEqExtensive

namespace VX

theorem offB_succ (G : GD) (i : ℕ) : offB G (i+1) = offB G i + 2 * mOf G i * mOf G i := by
  simp [offB, List.range_succ, List.sum_append]

theorem offB_mono (G : GD) {i j : ℕ} (h : i ≤ j) : offB G i ≤ offB G j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [offB_succ]; omega

theorem goodCode_length (d : Data) : (goodCode d).length = 2 * M d * M d := by
  simp [goodCode, List.length_flatMap, List.sum_replicate]; ring

theorem baseCode_length (G : GD) : (baseCode G).length = offB G (nP G) := by
  simp only [baseCode, List.length_flatMap, goodCode_length, offB]
  congr 1
  simp [M, dataI]

theorem replB_length (G : GD) (v : List Bool) (i : ℕ) (blk : List Bool)
    (hi : offB G (i+1) ≤ v.length) (hb : blk.length = 2 * mOf G i * mOf G i) :
    (replB G v i blk).length = v.length := by
  have := offB_succ G i
  simp only [replB, List.length_append, List.length_take, List.length_drop, hb]
  omega

theorem goodI_length (G : GD) (v : List Bool) (i : ℕ) :
    (goodI G v i).length = 2 * mOf G i * mOf G i := by
  simp [goodI, goodCode_length, M, dataI, uvt]

theorem offB_le_Nb (G : GD) : offB G (nP G) ≤ Nb G := by unfold Nb; omega

theorem bitsVal_append (l : List Bool) (b : Bool) :
    bitsVal (l ++ [b]) = 2 * bitsVal l + if b then 1 else 0 := by
  simp [bitsVal, List.foldl_append]

theorem bitsN_succ (N x : ℕ) : bitsN (N+1) x = bitsN N (x / 2) ++ [x.testBit 0] := by
  unfold bitsN
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    rw [show N + 1 - 1 - k = (N - 1 - k) + 1 by omega, Nat.testBit_succ]
  · simp

theorem toReal_inj (T : TFDP) (b b' : Fin T.m → Bool) (h : T.toReal b = T.toReal b') : b = b' := by
  funext τ
  have := congrFun h τ
  unfold TFDP.toReal at this
  cases hb : b τ <;> cases hb' : b' τ <;> simp_all

theorem pureThrough_iff (T : TFDP) (b : Fin T.m → Bool) (σ : Fin T.m) :
    T.toReal b ∈ T.pureThrough σ ↔ b σ = true ∧ b T.root = true ∧ ∀ j : Fin T.k,
      (Finset.univ.filter (fun a => T.dec a = some j ∧ b a = true)).card =
        if b (T.parent j) then 1 else 0 := by
  classical
  have hsp : T.toReal b ∈ T.seqPoly ↔ b T.root = true ∧ ∀ j : Fin T.k,
      (Finset.univ.filter (fun a => T.dec a = some j ∧ b a = true)).card =
        if b (T.parent j) then 1 else 0 := by
    unfold TFDP.seqPoly
    simp only [Set.mem_ofPred_eq]
    have hsum : ∀ j, ∑ a ∈ T.acts j, T.toReal b a =
        ((Finset.univ.filter (fun a => T.dec a = some j ∧ b a = true)).card : ℝ) := by
      intro j
      unfold TFDP.acts TFDP.toReal
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_filter]
    simp only [hsum]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨?_, fun j => ?_⟩
      · unfold TFDP.toReal at h1; by_contra hc; simp [hc] at h1
      · have := h2 j
        unfold TFDP.toReal at this
        split_ifs at this ⊢ <;> exact_mod_cast this.symm
    · rintro ⟨h1, h2⟩
      refine ⟨by simp [TFDP.toReal, h1], fun j => ?_, fun τ => ?_⟩
      · rw [h2 j]; unfold TFDP.toReal; split_ifs <;> simp
      · unfold TFDP.toReal; split_ifs <;> norm_num
  unfold TFDP.pureThrough TFDP.pure
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨b', hb', he⟩, hσ⟩
    have := toReal_inj T _ _ he; subst this
    rw [Finset.mem_filter] at hb'
    refine ⟨?_, hsp.1 hb'.2⟩
    unfold TFDP.toReal at hσ; by_contra hc; simp [hc] at hσ
  · rintro ⟨h1, h2⟩
    refine ⟨⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.2 h2⟩, rfl⟩, ?_⟩
    simp [TFDP.toReal, h1]

theorem gImg_getD (Γ : EFG) (i : Fin Γ.n) : (gImg Γ).1.getD i (0, [], []) = pdImg (Γ.T i) := by
  simp [gImg, List.getD_eq_getElem?_getD]

theorem lenF (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter (fun a : Fin n => p a = true)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
    cases h : p n <;> simp [h]

theorem dataI_gImg (Γ : EFG) (i : Fin Γ.n) (u : List ℚ) :
    dataI (gImg Γ) i u = (((Γ.T i).root : ℕ), List.ofFn (fun j => ((Γ.T i).parent j : ℕ)),
      List.ofFn (fun σ => decN ((Γ.T i).dec σ)), u) := by
  unfold dataI
  simp only []
  rw [gImg_getD]; rfl

theorem decN_eq (k : ℕ) (o : Option (Fin k)) (j : Fin k) : decN o = j + 1 ↔ o = some j := by
  cases o with
  | none => simp [decN]
  | some a => simp [decN, Fin.ext_iff]

theorem grid_getD (m a : ℕ) (f : ℕ → ℕ → Bool) (σ k : ℕ) (hσ : σ < a) (hk : k < m) :
    ((List.range a).flatMap fun σ => (List.range m).map (f σ)).getD (σ * m + k) false = f σ k := by
  induction a with
  | zero => omega
  | succ a ih =>
    have hlen : ((List.range a).flatMap fun σ => (List.range m).map (f σ)).length = a * m := by
      simp [List.length_flatMap, List.sum_replicate]
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge σ a with h | h
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith), ← List.getD_eq_getElem?_getD, ih h]
    · have : σ = a := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp [hk]

theorem idx_lt (σ k m : ℕ) (hσ : σ < m) (hk : k < m) : σ * m + k < m * m := by nlinarith

theorem count_onehot (m c : ℕ) (hc : c < m) : ((List.range m).map (fun k => k == c)).count true = 1 := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, lenF]
  rw [Finset.card_eq_one]
  refine ⟨⟨c, hc⟩, ?_⟩
  ext a; simp [Fin.ext_iff]

theorem all_congr' {l : List ℕ} {f g : ℕ → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- rows read from a block of bits agreeing with another vertex. -/
theorem rows_congr (G : GD) (v w : List Bool) (j : ℕ)
    (h : ∀ p, p < 2 * mOf G j * mOf G j → bitAt w (offB G j + p) = bitAt v (offB G j + p))
    (σ : ℕ) (hσ : σ < mOf G j) :
    rkRow G w j σ = rkRow G v j σ ∧ plRow G w j σ = plRow G v j σ := by
  constructor
  · unfold rkRow
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    rw [add_assoc]
    exact h _ (by have := idx_lt σ k _ hσ hk; nlinarith)
  · unfold plRow
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    rw [show offB G j + mOf G j * mOf G j + σ * mOf G j + k =
      offB G j + (mOf G j * mOf G j + (σ * mOf G j + k)) by ring]
    exact h _ (by have := idx_lt σ k _ hσ hk; nlinarith)

theorem valid_congr (G : GD) (v w : List Bool) (j : ℕ)
    (h : ∀ p, p < 2 * mOf G j * mOf G j → bitAt w (offB G j + p) = bitAt v (offB G j + p)) :
    validRank G w j = validRank G v j ∧
      ∀ σ, σ < mOf G j → validPlan G w j σ = validPlan G v j σ := by
  constructor
  · unfold validRank
    congr 1
    · apply all_congr'
      intro σ hσ
      rw [(rows_congr G v w j h σ (List.mem_range.1 hσ)).1]
    · apply all_congr'
      intro k _
      congr 2
      apply List.filter_congr
      intro σ hσ
      rw [(rows_congr G v w j h σ (List.mem_range.1 hσ)).1]
  · intro σ hσ
    simp only [validPlan, (rows_congr G v w j h σ hσ).2]

/-- the rows of a block holding a good code. -/
theorem blk_rows (G : GD) (w : List Bool) (i : ℕ) (d : Data) (hM : M d = mOf G i)
    (hb : ∀ p, p < 2 * mOf G i * mOf G i →
      bitAt w (offB G i + p) = (goodCode d).getD p false)
    (σ : ℕ) (hσ : σ < mOf G i) :
    rkRow G w i σ = (List.range (mOf G i)).map (fun k => k == kk d σ) ∧
    plRow G w i σ = (List.range (mOf G i)).map (fun τ => planBit d σ τ) := by
  have hA : ((List.range (M d)).flatMap fun σ => (List.range (M d)).map fun k => k == kk d σ).length
      = mOf G i * mOf G i := by
    simp [List.length_flatMap, List.sum_replicate, hM]
  constructor
  · unfold rkRow
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    have hlt := idx_lt σ k _ hσ hk
    rw [add_assoc, hb _ (by nlinarith)]
    unfold goodCode
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hA]; exact hlt),
      ← List.getD_eq_getElem?_getD, hM]
    exact grid_getD (mOf G i) (mOf G i) (fun σ k => k == kk d σ) σ k hσ hk
  · unfold plRow
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    have hlt := idx_lt σ k _ hσ hk
    rw [show offB G i + mOf G i * mOf G i + σ * mOf G i + k =
      offB G i + (mOf G i * mOf G i + (σ * mOf G i + k)) by ring, hb _ (by nlinarith)]
    unfold goodCode
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hA]; omega), hA,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, hM]
    exact grid_getD (mOf G i) (mOf G i) (fun σ τ => planBit d σ τ) σ k hσ hk


theorem onehot_idx (m c : ℕ) (hc : c < m) :
    ((List.range m).map (fun k => k == c)).idxOf true = c := by
  unfold List.idxOf
  rw [List.findIdx_eq (by simpa using hc)]
  simp only [List.getElem_map, List.getElem_range, beq_self_eq_true, true_and]
  intro j hj
  cases h : (j == c)
  · rfl
  · rw [beq_iff_eq] at h; omega

theorem replB_in (G : GD) (v : List Bool) (i : ℕ) (blk : List Bool) (hv : offB G i ≤ v.length)
    (p : ℕ) (hp : p < blk.length) :
    bitAt (replB G v i blk) (offB G i + p) = blk.getD p false := by
  unfold bitAt replB
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by simp), List.length_take, min_eq_left hv,
    Nat.add_sub_cancel_left, List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD]

theorem replB_lo (G : GD) (v : List Bool) (i : ℕ) (blk : List Bool) (hv : offB G i ≤ v.length)
    (k : ℕ) (hk : k < offB G i) : bitAt (replB G v i blk) k = bitAt v k := by
  unfold bitAt replB
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk,
    ← List.getD_eq_getElem?_getD]

theorem replB_hi (G : GD) (v : List Bool) (i : ℕ) (blk : List Bool)
    (hb : blk.length = 2 * mOf G i * mOf G i) (hv : offB G (i+1) ≤ v.length)
    (k : ℕ) (hk : offB G (i+1) ≤ k) : bitAt (replB G v i blk) k = bitAt v k := by
  have hs := offB_succ G i
  unfold bitAt replB
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  simp only [List.length_append, List.length_take, hb]
  omega

theorem validV_iff (G : GD) (v : List Bool) : validV G v = true ↔
    ∀ i, i < nP G → validRank G v i = true ∧
      ∀ σ, σ < mOf G i → validPlan G v i σ = true := by
  simp [validV, List.all_eq_true]

theorem rkRow_length (G : GD) (v : List Bool) (i σ : ℕ) : (rkRow G v i σ).length = mOf G i := by
  simp [rkRow]

theorem plRow_length (G : GD) (v : List Bool) (i σ : ℕ) : (plRow G v i σ).length = mOf G i := by
  simp [plRow]

theorem rank_facts (G : GD) (v : List Bool) (i : ℕ) (h : validRank G v i = true) :
    (∀ σ, σ < mOf G i → rk G v i σ < mOf G i) ∧
    ∀ σ σ', σ < mOf G i → σ' < mOf G i → rk G v i σ = rk G v i σ' → σ = σ' := by
  unfold validRank at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ σ, σ < mOf G i → rk G v i σ < mOf G i := by
    intro σ hσ
    have hmem : true ∈ rkRow G v i σ := List.count_pos_iff.1 (by rw [h1 σ hσ]; omega)
    have := List.idxOf_lt_length_of_mem hmem
    rwa [rkRow_length] at this
  have hget : ∀ σ, σ < mOf G i → (rkRow G v i σ).getD (rk G v i σ) false = true := by
    intro σ hσ
    have hl : (rkRow G v i σ).idxOf true < (rkRow G v i σ).length := by
      rw [rkRow_length]; exact hlt σ hσ
    unfold rk
    rw [List.getD_eq_getElem _ _ hl, List.getElem_idxOf hl]
  refine ⟨hlt, fun σ σ' hσ hσ' he => ?_⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h2 (rk G v i σ) (hlt σ hσ))
  have m1 : σ ∈ (List.range (mOf G i)).filter (fun s => (rkRow G v i s).getD (rk G v i σ) false) :=
    List.mem_filter.2 ⟨List.mem_range.2 hσ, hget σ hσ⟩
  have m2 : σ' ∈ (List.range (mOf G i)).filter (fun s => (rkRow G v i s).getD (rk G v i σ) false) :=
    List.mem_filter.2 ⟨List.mem_range.2 hσ', by rw [he]; exact hget σ' hσ'⟩
  rw [ha, List.mem_singleton] at m1 m2
  rw [m1, m2]

theorem flatMap_getD (n : ℕ) (B : ℕ → List Bool) (j p : ℕ) (hj : j < n) (hp : p < (B j).length) :
    ((List.range n).flatMap B).getD (((List.range j).map (fun k => (B k).length)).sum + p) false =
      (B j).getD p false := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + (r + 1) := ⟨n - j - 1, by omega⟩
  rw [List.range_add, List.range_succ_eq_map, List.flatMap_append, List.map_cons,
    List.flatMap_cons, Nat.add_zero]
  have hl : ((List.range j).flatMap B).length = ((List.range j).map (fun k => (B k).length)).sum := by
    rw [List.length_flatMap]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left hp, ← List.getD_eq_getElem?_getD]

theorem baseCode_getD (G : GD) (j p : ℕ) (hj : j < nP G) (hp : p < 2 * mOf G j * mOf G j) :
    (baseCode G).getD (offB G j + p) false =
      (goodCode (dataI G j ((List.range (mOf G j)).map fun _ => 0))).getD p false := by
  have hlen : ∀ k, (goodCode (dataI G k ((List.range (mOf G k)).map fun _ => 0))).length =
      2 * mOf G k * mOf G k := by
    intro k; rw [goodCode_length]; simp [M, dataI]
  have ho : offB G j = ((List.range j).map (fun k =>
      (goodCode (dataI G k ((List.range (mOf G k)).map fun _ => 0))).length)).sum := by
    unfold offB; congr 1; apply List.map_congr_left; intro k _; rw [hlen]
  rw [ho]
  exact flatMap_getD (nP G) (fun k => goodCode (dataI G k ((List.range (mOf G k)).map fun _ => 0)))
    j p hj (by rw [hlen]; exact hp)

theorem xt_congr (G : GD) (v w : List Bool) (j : ℕ)
    (h : ∀ p, p < 2 * mOf G j * mOf G j → bitAt w (offB G j + p) = bitAt v (offB G j + p)) :
    xt G w j = xt G v j := by
  unfold xt
  apply List.map_congr_left
  intro τ _
  congr 1
  apply List.map_congr_left
  intro σ hσ
  have hr := rows_congr G v w j h σ (List.mem_range.1 hσ)
  unfold rk
  rw [hr.1, hr.2]

theorem dataI_eq_dataT (Γ : EFG) (i : Fin Γ.n) (l : List ℚ) (hl : l.length = (Γ.T i).m) :
    dataI (gImg Γ) i l = dataT (Γ.T i) (fun τ => l.getD τ 0) := by
  rw [dataI_gImg]
  unfold dataT
  congr
  apply List.ext_getElem (by simp [hl])
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

end VX

section
variable (Γ : EFG)

/-- the plan row `σ` of player `i` in the vertex `v`, as a Boolean vector. -/
def rowB (v : List Bool) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : Fin (Γ.T i).m → Bool :=
  fun τ => (plRow (gImg Γ) v i σ).getD τ false

/-- the integer plan mixture of the vertex `v`. -/
def Xof (v : List Bool) : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℕ := fun i τ =>
  ∑ σ : Fin (Γ.T i).m,
    if rowB Γ v i σ τ then Bs (gImg Γ) ^ ((Γ.T i).m - 1 - rk (gImg Γ) v i σ) else 0

/-- the utility vector used by the successor for player `i`. -/
def uq (v : List Bool) (i : Fin Γ.n) : Fin (Γ.T i).m → ℚ :=
  fun τ => (uvt (gImg Γ) (xProf (gImg Γ) v) i).getD τ 0

/-- the base vertex (padded). -/
def v0 : List Bool :=
  baseCode (gImg Γ) ++ List.replicate (Nb (gImg Γ) - offB (gImg Γ) (nP (gImg Γ))) false

theorem xProf_eq (v : List Bool) : xProf (gImg Γ) v = lprof Γ (Xof Γ v) := by
  apply List.ext_getElem
  · simp [xProf, lprof, nP_gImg]
  · intro i h1 h2
    have hi : i < Γ.n := by simpa [lprof] using h2
    simp only [xProf, lprof, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold xt
    have hm : mOf (gImg Γ) i = (Γ.T ⟨i, hi⟩).m := mOf_gImg Γ ⟨i, hi⟩
    rw [hm]
    apply List.ext_getElem (by simp)
    intro τ h3 h4
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [lsumR]
    rfl

theorem validPlan_iff (v : List Bool) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    validPlan (gImg Γ) v i σ = true ↔
      (Γ.T i).toReal (rowB Γ v i σ) ∈ (Γ.T i).pureThrough σ := by
  classical
  rw [VX.pureThrough_iff]
  have hm := mOf_gImg Γ i
  have hd := VX.dataI_gImg Γ i []
  simp only [validPlan, hd]
  have hrow : ∀ τ : Fin (Γ.T i).m, rowB Γ v i σ τ = (plRow (gImg Γ) v i σ).getD τ false :=
    fun τ => rfl
  simp only [hrow]
  generalize plRow (gImg Γ) v i σ = bl
  rw [hm]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, List.length_ofFn]
  have hpar : ∀ j : Fin (Γ.T i).k, parOf (((Γ.T i).root : ℕ), List.ofFn (fun j => ((Γ.T i).parent j : ℕ)),
      List.ofFn (fun σ => decN ((Γ.T i).dec σ)), ([] : List ℚ)) j = (Γ.T i).parent j := by
    intro j; simp [parOf, List.getD_eq_getElem?_getD]
  have hcnt : ∀ j : Fin (Γ.T i).k,
      (((List.range (Γ.T i).m).filter (fun a => decOf (((Γ.T i).root : ℕ),
        List.ofFn (fun j => ((Γ.T i).parent j : ℕ)), List.ofFn (fun σ => decN ((Γ.T i).dec σ)),
        ([] : List ℚ)) a == j + 1)).filter (fun a => bl.getD a false)).length =
      (Finset.univ.filter (fun a : Fin (Γ.T i).m => (Γ.T i).dec a = some j ∧
        bl.getD a false = true)).card := by
    intro j
    rw [List.filter_filter, VX.lenF]
    congr 1
    apply Finset.filter_congr
    intro a _
    simp [decOf, List.getD_eq_getElem?_getD, VX.decN_eq, and_comm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun j => ?_⟩
    rw [← hcnt j, h3 j j.2, hpar j]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun j hj => ?_⟩
    have := h3 ⟨j, hj⟩
    rw [← hcnt ⟨j, hj⟩, ← hpar ⟨j, hj⟩] at this
    exact this

theorem valid_rank (v : List Bool) (hv : validV (gImg Γ) v = true) (i : Fin Γ.n) :
    (∀ σ : Fin (Γ.T i).m, rk (gImg Γ) v i σ < (Γ.T i).m) ∧
    ∀ σ σ' : Fin (Γ.T i).m, rk (gImg Γ) v i σ = rk (gImg Γ) v i σ' → σ = σ' := by
  have hi : (i : ℕ) < nP (gImg Γ) := by rw [nP_gImg]; exact i.2
  have hm := mOf_gImg Γ i
  have hf := VX.rank_facts (gImg Γ) v i ((VX.validV_iff (gImg Γ) v).1 hv i hi).1
  refine ⟨fun σ => ?_, fun σ σ' h => ?_⟩
  · have := hf.1 σ (by rw [hm]; exact σ.2); rwa [hm] at this
  · exact Fin.ext (hf.2 σ σ' (by rw [hm]; exact σ.2) (by rw [hm]; exact σ'.2) h)

theorem valid_plan (v : List Bool) (hv : validV (gImg Γ) v = true) (i : Fin Γ.n)
    (σ : Fin (Γ.T i).m) : (Γ.T i).toReal (rowB Γ v i σ) ∈ (Γ.T i).pureThrough σ := by
  have hi : (i : ℕ) < nP (gImg Γ) := by rw [nP_gImg]; exact i.2
  have hm := mOf_gImg Γ i
  exact (validPlan_iff Γ v i σ).1
    (((VX.validV_iff (gImg Γ) v).1 hv i hi).2 σ (by rw [hm]; exact σ.2))

/-- a block holding the good code of player `i` gives a valid block with the good ranking and plans. -/
theorem vx_good_blk (w : List Bool) (i : Fin Γ.n) (u : Fin (Γ.T i).m → ℚ)
    (hb : ∀ p, p < 2 * mOf (gImg Γ) i * mOf (gImg Γ) i →
      bitAt w (offB (gImg Γ) i + p) = (goodCode (dataT (Γ.T i) u)).getD p false) :
    validRank (gImg Γ) w i = true ∧ (∀ σ, σ < mOf (gImg Γ) i → validPlan (gImg Γ) w i σ = true) ∧
    ∀ σ : Fin (Γ.T i).m, rk (gImg Γ) w i σ = kk (dataT (Γ.T i) u) σ ∧
      rowB Γ w i σ = fun τ : Fin (Γ.T i).m => planBit (dataT (Γ.T i) u) σ τ := by
  have hm := mOf_gImg Γ i
  have hM : M (dataT (Γ.T i) u) = mOf (gImg Γ) i := by rw [M_T, hm]
  have hrows := VX.blk_rows (gImg Γ) w i _ hM hb
  obtain ⟨hlt, hinj, -⟩ := good_rank (Γ.T i) u
  have hrow : ∀ σ : Fin (Γ.T i).m,
      rowB Γ w i σ = fun τ : Fin (Γ.T i).m => planBit (dataT (Γ.T i) u) σ τ := by
    intro σ; funext τ
    unfold rowB
    rw [(hrows σ (by rw [hm]; exact σ.2)).2, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by rw [hm]; exact τ.2)]
    rfl
  have hrk : ∀ σ : Fin (Γ.T i).m, rk (gImg Γ) w i σ = kk (dataT (Γ.T i) u) σ := by
    intro σ
    unfold rk
    rw [(hrows σ (by rw [hm]; exact σ.2)).1]
    exact VX.onehot_idx _ _ (by rw [hm]; exact hlt σ)
  refine ⟨?_, ?_, fun σ => ⟨hrk σ, hrow σ⟩⟩
  · unfold validRank
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro σ hσ
      rw [(hrows σ hσ).1]
      exact VX.count_onehot _ _ (by rw [hm]; exact hlt ⟨σ, by rw [← hm]; exact hσ⟩)
    · intro k hk
      rw [List.filter_congr (q := fun σ => k == kk (dataT (Γ.T i) u) σ) (fun σ hσ => by
        rw [(hrows σ (List.mem_range.1 hσ)).1, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hk]; rfl)]
      rw [hm] at hk ⊢
      rw [VX.lenF, Finset.card_eq_one]
      let f : Fin (Γ.T i).m → Fin (Γ.T i).m := fun σ => ⟨kk (dataT (Γ.T i) u) σ, hlt σ⟩
      have finj : Function.Injective f := fun a b h => hinj a b (congrArg Fin.val h)
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 finj) ⟨k, hk⟩
      refine ⟨s, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, beq_iff_eq]
      constructor
      · intro ha
        apply finj
        rw [hs]; exact Fin.ext ha.symm
      · intro ha; subst ha
        have := congrArg Fin.val hs
        exact this.symm
  · intro σ hσ
    have h1 := (validPlan_iff Γ w i ⟨σ, by rw [← hm]; exact hσ⟩).2
    apply h1
    rw [hrow]
    exact (good_plan (Γ.T i) u ⟨σ, by rw [← hm]; exact hσ⟩).1

/-- the successor's replacement block of player `i` decodes to the good vertex, keeps the
other players, keeps validity and the length. -/
theorem good_replace (v : List Bool) (hlen : v.length = Nb (gImg Γ))
    (hv : validV (gImg Γ) v = true) (i : Fin Γ.n) :
    (replB (gImg Γ) v i (goodI (gImg Γ) v i)).length = Nb (gImg Γ) ∧
    validV (gImg Γ) (replB (gImg Γ) v i (goodI (gImg Γ) v i)) = true ∧
    (∀ j, j ≠ i → ∀ σ : Fin (Γ.T j).m,
      rk (gImg Γ) (replB (gImg Γ) v i (goodI (gImg Γ) v i)) j σ = rk (gImg Γ) v j σ ∧
      rowB Γ (replB (gImg Γ) v i (goodI (gImg Γ) v i)) j σ = rowB Γ v j σ) ∧
    ∀ σ : Fin (Γ.T i).m,
      rk (gImg Γ) (replB (gImg Γ) v i (goodI (gImg Γ) v i)) i σ =
        kk (dataT (Γ.T i) (uq Γ v i)) σ ∧
      rowB Γ (replB (gImg Γ) v i (goodI (gImg Γ) v i)) i σ =
        fun τ : Fin (Γ.T i).m => planBit (dataT (Γ.T i) (uq Γ v i)) σ τ := by
  have hi : (i : ℕ) < nP (gImg Γ) := by rw [nP_gImg]; exact i.2
  have hgood : goodI (gImg Γ) v i = goodCode (dataT (Γ.T i) (uq Γ v i)) := by
    unfold goodI uq
    rw [VX.dataI_eq_dataT Γ i _ (by simp [uvt, mOf_gImg])]
  have hbl : (goodI (gImg Γ) v i).length = 2 * mOf (gImg Γ) i * mOf (gImg Γ) i :=
    VX.goodI_length _ v i
  have hNi : offB (gImg Γ) (i + 1) ≤ v.length := by
    rw [hlen]; exact le_trans (VX.offB_mono _ hi) (VX.offB_le_Nb _)
  have hNi' : offB (gImg Γ) i ≤ v.length := le_trans (VX.offB_mono _ (Nat.le_succ _)) hNi
  have hsi := VX.offB_succ (gImg Γ) i
  set w := replB (gImg Γ) v i (goodI (gImg Γ) v i) with hw
  have hin : ∀ p, p < 2 * mOf (gImg Γ) i * mOf (gImg Γ) i →
      bitAt w (offB (gImg Γ) i + p) = (goodCode (dataT (Γ.T i) (uq Γ v i))).getD p false := by
    intro p hp
    rw [hw, VX.replB_in _ v i _ hNi' p (by rw [hbl]; exact hp), hgood]
  have hout : ∀ j : ℕ, j < nP (gImg Γ) → j ≠ (i : ℕ) → ∀ p, p < 2 * mOf (gImg Γ) j * mOf (gImg Γ) j →
      bitAt w (offB (gImg Γ) j + p) = bitAt v (offB (gImg Γ) j + p) := by
    intro j hj hne p hp
    have hsj := VX.offB_succ (gImg Γ) j
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := VX.offB_mono (gImg Γ) (show j + 1 ≤ (i : ℕ) by omega)
      exact VX.replB_lo _ v i _ hNi' _ (by omega)
    · have := VX.offB_mono (gImg Γ) (show (i : ℕ) + 1 ≤ j by omega)
      exact VX.replB_hi _ v i _ hbl hNi _ (by omega)
  obtain ⟨g1, g2, g3⟩ := vx_good_blk Γ w i (uq Γ v i) hin
  refine ⟨VX.replB_length _ v i _ hNi hbl ▸ hlen, ?_, ?_, g3⟩
  · rw [VX.validV_iff]
    intro j hj
    by_cases hji : j = (i : ℕ)
    · subst hji; exact ⟨g1, g2⟩
    · have hc := VX.valid_congr (gImg Γ) v w j (hout j hj hji)
      have hvj := (VX.validV_iff (gImg Γ) v).1 hv j hj
      refine ⟨hc.1 ▸ hvj.1, fun σ hσ => (hc.2 σ hσ) ▸ hvj.2 σ hσ⟩
  · intro j hj σ
    have hjn : (j : ℕ) < nP (gImg Γ) := by rw [nP_gImg]; exact j.2
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
    have hr := VX.rows_congr (gImg Γ) v w j (hout j hjn hne) σ
      (by rw [mOf_gImg]; exact σ.2)
    refine ⟨?_, ?_⟩
    · unfold rk; rw [hr.1]
    · funext τ; unfold rowB; rw [hr.2]

/-- the base vertex is valid, has `Nb` bits, and its profile is the hybrid anchor. -/
theorem base_valid :
    (v0 Γ).length = Nb (gImg Γ) ∧ validV (gImg Γ) (v0 Γ) = true ∧
    xProf (gImg Γ) (baseCode (gImg Γ)) = xProf (gImg Γ) (v0 Γ) := by
  have hNb := VX.offB_le_Nb (gImg Γ)
  have hbl := VX.baseCode_length (gImg Γ)
  have hpre : ∀ k, k < offB (gImg Γ) (nP (gImg Γ)) → bitAt (v0 Γ) k = bitAt (baseCode (gImg Γ)) k := by
    intro k hk
    unfold v0 bitAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hbl]; exact hk),
      ← List.getD_eq_getElem?_getD]
  have hin : ∀ j, j < nP (gImg Γ) → ∀ p, p < 2 * mOf (gImg Γ) j * mOf (gImg Γ) j →
      bitAt (v0 Γ) (offB (gImg Γ) j + p) = bitAt (baseCode (gImg Γ)) (offB (gImg Γ) j + p) := by
    intro j hj p hp
    apply hpre
    have h1 := VX.offB_succ (gImg Γ) j
    have h2 := VX.offB_mono (gImg Γ) (show j + 1 ≤ nP (gImg Γ) by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold v0
    simp only [List.length_append, hbl, List.length_replicate]; omega
  · rw [VX.validV_iff]
    intro j hj
    have hjn : j < Γ.n := by rw [nP_gImg] at hj; exact hj
    have hzero : dataI (gImg Γ) j ((List.range (mOf (gImg Γ) j)).map fun _ => 0) =
        dataT (Γ.T ⟨j, hjn⟩) (fun τ => ((List.range (mOf (gImg Γ) j)).map fun _ => (0 : ℚ)).getD τ 0) :=
      VX.dataI_eq_dataT Γ ⟨j, hjn⟩ _ (by simp [mOf_gImg Γ ⟨j, hjn⟩])
    have hb : ∀ p, p < 2 * mOf (gImg Γ) (⟨j, hjn⟩ : Fin Γ.n) * mOf (gImg Γ) (⟨j, hjn⟩ : Fin Γ.n) →
        bitAt (v0 Γ) (offB (gImg Γ) (⟨j, hjn⟩ : Fin Γ.n) + p) =
          (goodCode (dataT (Γ.T ⟨j, hjn⟩)
            (fun τ => ((List.range (mOf (gImg Γ) j)).map fun _ => (0 : ℚ)).getD τ 0))).getD p false := by
      intro p hp
      rw [hin j hj p hp]
      unfold bitAt
      rw [VX.baseCode_getD (gImg Γ) j p hj hp, hzero]
    obtain ⟨g1, g2, -⟩ := vx_good_blk Γ (v0 Γ) ⟨j, hjn⟩ _ hb
    exact ⟨g1, g2⟩
  · unfold xProf
    apply List.map_congr_left
    intro j hj
    exact (VX.xt_congr (gImg Γ) (baseCode (gImg Γ)) (v0 Γ) j (hin j (List.mem_range.1 hj))).symm

end

section
variable (G : GD)

theorem Sv_len (v : List Bool) (hlen : v.length = Nb G) : (Sv G v).length = Nb G := by
  unfold Sv
  split_ifs with hv
  · split
    · rename_i i hi
      have him := List.mem_of_find?_eq_some hi
      have hi' : i < nP G := List.mem_range.1 him
      rw [VX.replB_length G v i _ _ (VX.goodI_length G v i), hlen]
      rw [hlen]; exact le_trans (VX.offB_mono G hi') (VX.offB_le_Nb G)
    · exact hlen
  · have := VX.offB_le_Nb G
    simp only [List.length_append, VX.baseCode_length, List.length_replicate]; omega

theorem Vv_len (v : List Bool) : (Vv G v).length = Nb G := by
  unfold Vv; split_ifs <;> simp [bitsN]

theorem bitsVal_bitsN (N x : ℕ) (hx : x < 2 ^ N) : bitsVal (bitsN N x) = x := by
  induction N generalizing x with
  | zero => simp at hx; subst hx; simp [bitsN, bitsVal]
  | succ N ih =>
    rw [VX.bitsN_succ, VX.bitsVal_append, ih (x / 2) (by rw [pow_succ] at hx; omega)]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

theorem bitsVal_true (N : ℕ) : bitsVal (List.replicate N true) = 2 ^ N - 1 := by
  induction N with
  | zero => simp [bitsVal]
  | succ N ih =>
    rw [List.replicate_succ', VX.bitsVal_append, ih, pow_succ]
    have := Nat.one_le_two_pow (n := N)
    simp; omega

theorem Cst_lt : 2 * Cst G + 2 < 2 ^ Nb G := by
  have h1 := Nat.lt_size_self (2 * Cst G + 2)
  have h2 : 2 ^ Nat.size (2 * Cst G + 2) ≤ 2 ^ Nb G :=
    Nat.pow_le_pow_right (by norm_num) (by unfold Nb; omega)
  omega

end

namespace VX

open AMRangeAvoid.Characterization

theorem readUnary_rep (k : ℕ) (rest : List Bool) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame (x rest : List Bool) : readFrame (frame x ++ rest) = some (x, rest) := by
  have : frame x ++ rest = List.replicate x.length true ++ false :: (x ++ rest) := by
    simp [frame]
  rw [this]
  simp [readFrame, readUnary_rep]

theorem readFrames_tupleCode2 (a b : List Bool) :
    readFrames 2 (tupleCode [a, b]) = some ([a, b], []) := by
  have : tupleCode [a, b] = frame a ++ (frame b ++ []) := by
    simp [tupleCode]
  rw [this]
  have h2 : readFrame (frame b) = some (b, []) := by simpa using readFrame_frame b []
  simp [readFrames, readFrame_frame, h2]

theorem encBits_getD (v l : List Bool) (k : ℕ) (hk : k < v.length) :
    (v.flatMap (fun b => [true, b]) ++ l).getD (2 * k + 1) false = v.getD k false := by
  induction v generalizing k with
  | nil => simp at hk
  | cons a v ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.flatMap_cons, List.length_cons] at hk ⊢
      rw [show 2 * (k+1) + 1 = (2 * k + 1) + 2 by ring]
      simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
      simpa using ih k (by omega)

end VX

open AMRangeAvoid.Characterization in
theorem SF_tuple (c v : List Bool) : SF (tupleCode [c, v]) = Sv (parseG c) v := by
  simp [SF, VX.readFrames_tupleCode2]

open AMRangeAvoid.Characterization in
theorem VF_tuple (c v : List Bool) : VF (tupleCode [c, v]) = Vv (parseG c) v := by
  simp [VF, VX.readFrames_tupleCode2]

theorem ansF_encBits (c v : List Bool) :
    ansF c (ProperEqExtensive.encBits v) = decodeAns (parseG c) v := by
  unfold ansF
  congr 1
  have hlen : (ProperEqExtensive.encBits v).length / 2 = v.length := by
    have : (ProperEqExtensive.encBits v).length = 2 * v.length + 1 := by
      simp [ProperEqExtensive.encBits, ProperEqExtensive.encList, List.length_flatMap,
        List.sum_replicate]; ring
    omega
  rw [hlen]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hk : k < v.length := by simpa using h1
  have := VX.encBits_getD v [false] k hk
  simp only [ProperEqExtensive.encBits, ProperEqExtensive.encList] at this ⊢
  rw [this, List.getD_eq_getElem _ _ hk]


theorem decodeAns_eq (Γ : EFG) (v : List Bool) (hv : validV (gImg Γ) v = true)
    (σ0 : ∀ i, Fin (Γ.T i).m) (h0 : ∀ i : Fin Γ.n, rk (gImg Γ) v i (σ0 i) = 0) :
    decodeAns (gImg Γ) v =
      Γ.encProfile (fun (i : Fin Γ.n) (τ : Fin (Γ.T i).m) =>
        if rowB Γ v i (σ0 i) τ then (1 : ℚ) else 0) := by
  unfold decodeAns EFG.encProfile encRatVec
  congr 1
  apply List.ext_getElem (by simp [nP_gImg])
  intro i h1 h2
  have hi : i < Γ.n := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  congr 1
  have hm : mOf (gImg Γ) i = (Γ.T ⟨i, hi⟩).m := mOf_gImg Γ ⟨i, hi⟩
  have hr := valid_rank Γ v hv ⟨i, hi⟩
  have hfind : (List.range (mOf (gImg Γ) i)).find? (fun σ => rk (gImg Γ) v i σ == 0) =
      some ((σ0 ⟨i, hi⟩ : Fin (Γ.T ⟨i, hi⟩).m) : ℕ) := by
    cases hf : (List.range (mOf (gImg Γ) i)).find? (fun σ => rk (gImg Γ) v i σ == 0) with
    | none =>
      rw [List.find?_eq_none] at hf
      have := hf (σ0 ⟨i, hi⟩) (List.mem_range.2 (by rw [hm]; exact (σ0 ⟨i, hi⟩).2))
      exact absurd (by simpa using h0 ⟨i, hi⟩) this
    | some x =>
      have hx := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have hpx := List.find?_some hf
      rw [beq_iff_eq] at hpx
      rw [hm] at hx
      have := hr.2 ⟨x, hx⟩ (σ0 ⟨i, hi⟩) (by rw [h0 ⟨i, hi⟩]; exact hpx)
      rw [← this]
  unfold topPlan
  simp only [hfind, Option.getD_some]
  apply List.ext_getElem (by simp [plRow, hm])
  intro τ h3 h4
  have hτ : τ < (Γ.T ⟨i, hi⟩).m := by simpa using h4
  simp only [List.getElem_map, List.getElem_ofFn]
  unfold rowB
  have h5 : τ < (plRow (gImg Γ) v i ↑(σ0 ⟨i, hi⟩)).length := by simpa using h3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h5, Option.getD_some]

end ProperEqExtensive.PLSA


-- ===== MainA =====

/-! Generic lemmas for the PLS assembly. -/

namespace ProperEqExtensive.PLSM

open ProperEqExtensive

theorem ip_le_ustar (T : TFDP) (u s : Fin T.m → ℝ) (σ : Fin T.m) (hs : s ∈ T.pureThrough σ) :
    ip u s ≤ T.ustar u σ := by
  classical
  unfold TFDP.pureThrough TFDP.pure at hs
  rw [Finset.mem_filter, Finset.mem_image] at hs
  obtain ⟨⟨b, hb, rfl⟩, hσ⟩ := hs
  have hmem := (Finset.mem_filter.1 hb).2
  rw [L41a.l41a_ustar_eq]
  exact le_csSup (L41a.l41a_bdd T u σ) ⟨_, ⟨hmem, hσ⟩, rfl⟩

/-- rearrangement: the ranking `kk` that sorts `a` decreasingly maximizes the weighted sum. -/
theorem rearr {m : ℕ} (a : Fin m → ℝ) (kk : Fin m → ℕ) (hlt : ∀ σ, kk σ < m)
    (hinj : ∀ σ σ', kk σ = kk σ' → σ = σ')
    (hcons : ∀ σ σ', a σ < a σ' → kk σ' < kk σ) (π' : Fin m ≃ Fin m) (B : ℝ) (hB : 1 < B) :
    ∑ σ, B ^ (m - 1 - (π' σ : ℕ)) * a σ ≤ ∑ σ, B ^ (m - 1 - kk σ) * a σ := by
  set κ : Fin m ≃ Fin m := Equiv.ofBijective (fun σ => (⟨kk σ, hlt σ⟩ : Fin m))
    (Finite.injective_iff_bijective.1 fun σ σ' h => hinj σ σ' (by simpa using congrArg Fin.val h))
    with hκ
  set g : Fin m → ℝ := fun σ => B ^ (m - 1 - kk σ) with hg
  have hmon : Monovary a g := by
    intro i j hij
    simp only [hg] at hij
    have : m - 1 - kk i < m - 1 - kk j := (pow_lt_pow_iff_right₀ hB).1 hij
    have hji : kk j < kk i := by have := hlt i; have := hlt j; omega
    by_contra hc
    push Not at hc
    have := hcons j i hc
    omega
  have key := hmon.sum_mul_comp_perm_le_sum_mul (σ := (π'.trans κ.symm))
  have e : ∀ σ, g ((π'.trans κ.symm) σ) = B ^ (m - 1 - (π' σ : ℕ)) := by
    intro σ
    simp only [hg, Equiv.trans_apply]
    have : kk (κ.symm (π' σ)) = (π' σ : ℕ) := by
      have h := κ.apply_symm_apply (π' σ)
      rw [hκ, Equiv.ofBijective_apply] at h
      exact congrArg Fin.val h
    rw [this]
  simp only [e] at key
  calc ∑ σ, B ^ (m - 1 - (π' σ : ℕ)) * a σ = ∑ σ, a σ * B ^ (m - 1 - (π' σ : ℕ)) := by
        congr 1; funext σ; ring
    _ ≤ ∑ σ, a σ * g σ := key
    _ = _ := by congr 1; funext σ; simp only [hg]; ring

/-- plan mixtures with weights `η^π` are rescaled integer mixtures with weights `B^{m-1-π}`. -/
theorem mix_eq {m : ℕ} (π : Fin m ≃ Fin m) (bb : Fin m → ℝ) (B : ℝ) (hB : 0 < B) :
    ∑ σ, (1 / B) ^ (π σ : ℕ) * bb σ =
      (1 / B) ^ (m - 1) * ∑ σ, B ^ (m - 1 - (π σ : ℕ)) * bb σ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hk : (π σ : ℕ) + (m - 1 - (π σ : ℕ)) = m - 1 := by have := (π σ).2; omega
  have e : (1 / B) ^ (m - 1) = (1 / B) ^ (π σ : ℕ) * (1 / B) ^ (m - 1 - (π σ : ℕ)) := by
    rw [← pow_add, hk]
  have e2 : (1 / B) ^ (m - 1 - (π σ : ℕ)) * B ^ (m - 1 - (π σ : ℕ)) = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hB.ne', one_pow]
  rw [e, mul_assoc, ← mul_assoc ((1 / B) ^ (m - 1 - (π σ : ℕ))), e2, one_mul]

theorem sum_pow_perm {m : ℕ} (π π' : Fin m ≃ Fin m) (η : ℝ) :
    ∑ σ, η ^ (π σ : ℕ) = ∑ σ, η ^ (π' σ : ℕ) := by
  rw [Equiv.sum_comp π (fun k => η ^ (k : ℕ)), Equiv.sum_comp π' (fun k => η ^ (k : ℕ))]

/-- the utility is multilinear: scaling every player's vector scales it by the product. -/
theorem U_smul (Γ : EFG) (k : Fin Γ.n) (c : Fin Γ.n → ℝ) (y : Γ.Profile) :
    Γ.U k (fun j τ => c j * y j τ) = (∏ j, c j) * Γ.U k y := by
  unfold EFG.U
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [Finset.prod_mul_distrib]; ring

end ProperEqExtensive.PLSM


-- ===== MainB =====

namespace ProperEqExtensive.PLSM

open ProperEqExtensive

theorem ip_sum {m : ℕ} (u : Fin m → ℝ) (w : Fin m → ℝ) (b : Fin m → Fin m → ℝ) :
    ip u (fun τ => ∑ σ, w σ * b σ τ) = ∑ σ, w σ * ip u (b σ) := by
  unfold ip
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- the good vertex beats every plan mixture of player `i`. -/
theorem hnd_core (Γ : EFG) (i : Fin Γ.n) (XR : Γ.Profile) (Q : ℝ) (hQ : 0 < Q)
    (u' : Fin (Γ.T i).m → ℝ) (hu' : ∀ τ, u' τ = Q * Γ.uvec i XR τ)
    (kk : Fin (Γ.T i).m → ℕ) (hlt : ∀ σ, kk σ < (Γ.T i).m)
    (hinj : ∀ σ σ', kk σ = kk σ' → σ = σ')
    (hcons : ∀ σ σ', (Γ.T i).ustar u' σ < (Γ.T i).ustar u' σ' → kk σ' < kk σ)
    (pv : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ)
    (hpv : ∀ σ, ip u' (pv σ) = (Γ.T i).ustar u' σ) (B : ℝ) (hB : 1 < B)
    (hno : Γ.U i (Function.update XR i
        (fun τ => ∑ σ, B ^ ((Γ.T i).m - 1 - kk σ) * pv σ τ)) ≤ Γ.U i XR)
    (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ)
    (hb' : ∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) :
    Γ.U i (Function.update XR i
        (fun τ => ∑ σ, B ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ)) ≤ Γ.U i XR := by
  have hip : ∀ y, Q * Γ.U i (Function.update XR i y) = ip u' y := by
    intro y
    rw [(Sec21.U_eq_ip_uvec Γ i XR y).1]
    unfold ip; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hu']; ring
  have h1 : ip u' (fun τ => ∑ σ, B ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ) ≤
      ip u' (fun τ => ∑ σ, B ^ ((Γ.T i).m - 1 - kk σ) * pv σ τ) := by
    rw [ip_sum, ip_sum]
    calc ∑ σ, B ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * ip u' (b' σ)
        ≤ ∑ σ, B ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * (Γ.T i).ustar u' σ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          exact mul_le_mul_of_nonneg_left (ip_le_ustar _ _ _ σ (hb' σ))
            (pow_nonneg (by linarith) _)
      _ ≤ ∑ σ, B ^ ((Γ.T i).m - 1 - kk σ) * (Γ.T i).ustar u' σ :=
          rearr _ kk hlt hinj hcons π' B hB
      _ = _ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hpv]
  rw [← hip, ← hip] at h1
  have := le_of_mul_le_mul_left h1 hQ
  linarith

/-- the plan-mixture profile at `η = 1/B` is a positive rescaling of the integer mixture. -/
theorem mixture_rescale (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (B : ℝ) (hB : 0 < B) :
    (fun j τ => (∑ σ, (1 / B) ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, (1 / B) ^ (π j σ : ℕ)) =
      fun j τ => ((1 / B) ^ ((Γ.T j).m - 1) / ∑ σ, (1 / B) ^ (π j σ : ℕ)) *
        ∑ σ, B ^ ((Γ.T j).m - 1 - (π j σ : ℕ)) * b j σ τ := by
  funext j τ
  rw [mix_eq (π j) (fun σ => b j σ τ) B hB]
  ring

theorem nf_of_noimp (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ)
    (Q P : ℕ) (hQ : 0 < Q)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (B : ℕ) (hB : Γ.terms.length * (P * ∏ j, (Γ.T j).m) + 2 ≤ B)
    (hnd : ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
      Γ.U i (Function.update
          (fun j τ => ∑ σ, (B : ℝ) ^ ((Γ.T j).m - 1 - (π j σ : ℕ)) * b j σ τ) i
          (fun τ => ∑ σ, (B : ℝ) ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ)) ≤
        Γ.U i (fun j τ => ∑ σ, (B : ℝ) ^ ((Γ.T j).m - 1 - (π j σ : ℕ)) * b j σ τ)) :
    Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by
  have hB0 : (0 : ℝ) < B := by have : 2 ≤ B := by omega
                               exact_mod_cast (show 0 < B by omega)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  refine (Sec5.planMixture_threshold Γ π b hb Q P hQ hpay (1 / B) (by positivity)
    (by rw [div_le_div_iff₀ hB0 (by norm_num)]; linarith) ?_ ?_).2
  · rw [one_div_mul_eq_div, div_lt_one hB0]
    have : ((Γ.terms.length * (P * ∏ j, (Γ.T j).m) : ℕ) : ℝ) + 2 ≤ B := by exact_mod_cast hB
    linarith
  · intro i π' b' hb'
    set c : Fin Γ.n → ℝ := fun j => (1 / (B : ℝ)) ^ ((Γ.T j).m - 1) /
      ∑ σ, (1 / (B : ℝ)) ^ (π j σ : ℕ) with hc
    have hcpos : ∀ j, 0 < c j := by
      intro j
      apply div_pos (by positivity)
      exact Finset.sum_pos (fun σ _ => by positivity) ⟨(π j).symm ⟨0, Fin.pos (Γ.T j).root⟩,
        Finset.mem_univ _⟩
    rw [mixture_rescale Γ π b (B : ℝ) hB0]
    have e' : (fun τ => (∑ σ, (1 / (B : ℝ)) ^ (π' σ : ℕ) * b' σ τ) /
        ∑ σ, (1 / (B : ℝ)) ^ (π' σ : ℕ)) =
        fun τ => c i * ∑ σ, (B : ℝ) ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ := by
      funext τ
      rw [mix_eq π' (fun σ => b' σ τ) B hB0, sum_pow_perm π' (π i), hc]
      ring
    rw [e']
    have hupd : Function.update (fun j τ => c j * ∑ σ, (B : ℝ) ^ ((Γ.T j).m - 1 - (π j σ : ℕ)) *
          b j σ τ) i (fun τ => c i * ∑ σ, (B : ℝ) ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ) =
        fun j τ => c j * Function.update
          (fun j τ => ∑ σ, (B : ℝ) ^ ((Γ.T j).m - 1 - (π j σ : ℕ)) * b j σ τ) i
          (fun τ => ∑ σ, (B : ℝ) ^ ((Γ.T i).m - 1 - (π' σ : ℕ)) * b' σ τ) j τ := by
      funext j τ
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hupd, U_smul, U_smul]
    exact mul_le_mul_of_nonneg_left (hnd i π' b' hb')
      (Finset.prod_nonneg fun j _ => (hcpos j).le)

end ProperEqExtensive.PLSM


-- ===== MainC =====

namespace ProperEqExtensive.PLSA

open ProperEqExtensive ProperEqExtensive.PLSM

section
variable (Γ : EFG)

theorem Qd_pos : 0 < Qd (gImg Γ) := by
  unfold Qd
  refine List.prod_pos fun a ha => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
  refine List.prod_pos fun d hd => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hd
  exact q.den_pos

theorem hpay_gImg : ∀ t ∈ Γ.terms, ∀ i : Fin Γ.n, ∃ z : ℤ,
    ((Qd (gImg Γ) : ℕ) : ℚ) * t.pay i = z ∧ |z| ≤ (Pt (gImg Γ) : ℕ) := by
  intro t ht i
  refine ⟨zq (gImg Γ) (tImg Γ t) i, (zq_gImg Γ t ht i).symm, ?_⟩
  refine (zq_abs_le _ _ _).trans ?_
  have : ((tImg Γ t).1.map (fun q => ((Qd (gImg Γ) : ℚ) * q).num.natAbs)).sum ≤ Pt (gImg Γ) := by
    unfold Pt
    exact List.le_sum_of_mem (List.mem_map.2 ⟨tImg Γ t, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩)
  exact_mod_cast this

theorem Bs_eq : Γ.terms.length * (Pt (gImg Γ) * ∏ j, (Γ.T j).m) + 2 = Bs (gImg Γ) := by
  have hL : LT (gImg Γ) = Γ.terms.length := by simp [LT, gImg]
  have hM : prodM (gImg Γ) = ∏ j, (Γ.T j).m := by
    unfold prodM; rw [nP_gImg, lprodR]
    exact Finset.prod_congr rfl fun j _ => mOf_gImg Γ j
  unfold Bs; rw [hL, hM, mul_assoc]

theorem Bs_ge : 2 ≤ Bs (gImg Γ) := by rw [← Bs_eq]; omega

end

section
variable (Γ : EFG) (v : List Bool) (hv : validV (gImg Γ) v = true)

/-- the ranking of a valid vertex as a permutation. -/
noncomputable def πr (i : Fin Γ.n) : Fin (Γ.T i).m ≃ Fin (Γ.T i).m :=
  Equiv.ofBijective (fun σ => (⟨rk (gImg Γ) v i σ, (valid_rank Γ v hv i).1 σ⟩ : Fin (Γ.T i).m))
    (Finite.injective_iff_bijective.1 fun σ σ' h =>
      (valid_rank Γ v hv i).2 σ σ' (by simpa using congrArg Fin.val h))

theorem πr_val (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : (πr Γ v hv i σ : ℕ) = rk (gImg Γ) v i σ := rfl

theorem Xof_cast (j : Fin Γ.n) (τ : Fin (Γ.T j).m) :
    (Xof Γ v j τ : ℝ) = ∑ σ, (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (πr Γ v hv j σ : ℕ)) *
      (Γ.T j).toReal (rowB Γ v j σ) τ := by
  unfold Xof; push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold TFDP.toReal
  rw [πr_val]
  split_ifs <;> simp

end

section
variable (Γ : EFG) (v : List Bool)

theorem Xof_replace (hlen : v.length = Nb (gImg Γ)) (hv : validV (gImg Γ) v = true) (i : Fin Γ.n) :
    (fun j τ => (Xof Γ (replB (gImg Γ) v i (goodI (gImg Γ) v i)) j τ : ℝ)) =
      Function.update (fun j τ => (Xof Γ v j τ : ℝ)) i
        (fun τ => ∑ σ : Fin (Γ.T i).m, (Bs (gImg Γ) : ℝ) ^ ((Γ.T i).m - 1 - kk (dataT (Γ.T i) (uq Γ v i)) σ) *
          planVec (Γ.T i) (uq Γ v i) σ τ) := by
  obtain ⟨-, -, hoth, hself⟩ := good_replace Γ v hlen hv i
  funext j τ
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    unfold Xof; push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(hself σ).1, (hself σ).2]
    unfold planVec
    split_ifs <;> simp
  · rw [Function.update_of_ne h]
    unfold Xof
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(hoth j h σ).1, (hoth j h σ).2]

theorem noimp_le (hlen : v.length = Nb (gImg Γ)) (hv : validV (gImg Γ) v = true) (i : Fin Γ.n) (hno : improves (gImg Γ) v i = false) :
    Γ.U i (Function.update (fun j τ => (Xof Γ v j τ : ℝ)) i
        (fun τ => ∑ σ : Fin (Γ.T i).m, (Bs (gImg Γ) : ℝ) ^ ((Γ.T i).m - 1 - kk (dataT (Γ.T i) (uq Γ v i)) σ) *
          planVec (Γ.T i) (uq Γ v i) σ τ)) ≤ Γ.U i (fun j τ => (Xof Γ v j τ : ℝ)) := by
  unfold improves at hno
  rw [decide_eq_false_iff_not, not_lt, xProf_eq, xProf_eq] at hno
  have h := (Int.cast_le (R := ℝ)).2 hno
  rw [Ut_eq, Ut_eq, Xof_replace Γ v hlen hv i] at h
  have hQ : (0 : ℝ) < Qd (gImg Γ) := by exact_mod_cast Qd_pos Γ
  exact le_of_mul_le_mul_left h hQ

theorem nf_valid (hlen : v.length = Nb (gImg Γ)) (hv : validV (gImg Γ) v = true) (hno : ∀ i : Fin Γ.n, improves (gImg Γ) v i = false) :
    Γ.IsNFProperEqPoint (fun i => (Γ.T i).toReal
      (rowB Γ v i ((πr Γ v hv i).symm ⟨0, Fin.pos (Γ.T i).root⟩))) := by
  have hBs : (1 : ℝ) < Bs (gImg Γ) := by exact_mod_cast (show 1 < Bs (gImg Γ) by have := Bs_ge Γ; omega)
  refine nf_of_noimp Γ (πr Γ v hv) (fun i σ => (Γ.T i).toReal (rowB Γ v i σ))
    (fun i σ => valid_plan Γ v hv i σ) (Qd (gImg Γ)) (Pt (gImg Γ)) (Qd_pos Γ) (hpay_gImg Γ)
    (Bs (gImg Γ)) (le_of_eq (Bs_eq Γ)) ?_
  intro i π' b' hb'
  have hX : (fun j τ => ∑ σ, (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (πr Γ v hv j σ : ℕ)) *
      (fun i σ => (Γ.T i).toReal (rowB Γ v i σ)) j σ τ) = fun j τ => (Xof Γ v j τ : ℝ) := by
    funext j τ; rw [Xof_cast Γ v hv j τ]
  rw [hX]
  have hu : ∀ τ, ((uq Γ v i τ : ℚ) : ℝ) =
      (Qd (gImg Γ) : ℝ) * Γ.uvec i (fun j τ => (Xof Γ v j τ : ℝ)) τ := by
    intro τ
    unfold uq; rw [xProf_eq]
    exact uvt_eq Γ (Xof Γ v) i τ
  obtain ⟨hlt, hinj, hcons⟩ := good_rank (Γ.T i) (uq Γ v i)
  exact hnd_core Γ i _ (Qd (gImg Γ)) (by exact_mod_cast Qd_pos Γ) _ hu
    (fun σ => kk (dataT (Γ.T i) (uq Γ v i)) σ) hlt hinj hcons
    (planVec (Γ.T i) (uq Γ v i)) (fun σ => (good_plan (Γ.T i) (uq Γ v i) σ).2)
    (Bs (gImg Γ)) hBs (noimp_le Γ v hlen hv i (hno i)) π' b' hb'

end

end ProperEqExtensive.PLSA


-- ===== MainD =====

namespace ProperEqExtensive.PLSA

open ProperEqExtensive ProperEqExtensive.PLSM

section
variable (Γ : EFG)

/-- common total weight of a player's plan mixture. -/
noncomputable def cT (j : Fin Γ.n) : ℝ :=
  ∑ k : Fin (Γ.T j).m, (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (k : ℕ))

theorem realizes_valid (w : List Bool) (hw : validV (gImg Γ) w = true) :
    Realizes Γ (cT Γ) (Xof Γ w) := by
  classical
  intro j
  set B : ℝ := (Bs (gImg Γ) : ℝ)
  refine ⟨fun s => ∑ σ, if (Γ.T j).toReal (rowB Γ w j σ) = s then
      B ^ ((Γ.T j).m - 1 - rk (gImg Γ) w j σ) else 0, ?_, ?_, ?_⟩
  · intro s
    refine Finset.sum_nonneg fun σ _ => ?_
    split_ifs
    · positivity
    · exact le_refl 0
  · rw [Finset.sum_comm]
    have hmem : ∀ σ, (Γ.T j).toReal (rowB Γ w j σ) ∈ (Γ.T j).pure := fun σ =>
      (Finset.mem_filter.1 (valid_plan Γ w hw j σ)).1
    simp only [Finset.sum_ite_eq, hmem, if_true]
    unfold cT
    rw [← Equiv.sum_comp (πr Γ w hw j) (fun k : Fin (Γ.T j).m => (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (k : ℕ)))]
    rfl
  · intro τ
    rw [Xof_cast Γ w hw j τ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmem : (Γ.T j).toReal (rowB Γ w j σ) ∈ (Γ.T j).pure :=
      (Finset.mem_filter.1 (valid_plan Γ w hw j σ)).1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    rw [if_pos hmem, πr_val]

theorem Ei_eq (j : Fin Γ.n) :
    (Ei (gImg Γ) j : ℝ) = cT Γ j := by
  unfold Ei cT
  rw [mOf_gImg, lsumR]
  push_cast
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Fin.revPerm, Fin.val_rev]
  congr 1; omega

theorem Xof_le (w : List Bool) (hw : validV (gImg Γ) w = true) (j : Fin Γ.n) (τ : Fin (Γ.T j).m) :
    Xof Γ w j τ ≤ Ei (gImg Γ) j := by
  have h : (Xof Γ w j τ : ℝ) ≤ cT Γ j := by
    rw [Xof_cast Γ w hw j τ]
    unfold cT
    rw [← Equiv.sum_comp (πr Γ w hw j) (fun k : Fin (Γ.T j).m => (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (k : ℕ)))]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h01 : (Γ.T j).toReal (rowB Γ w j σ) τ ≤ 1 := by
      unfold TFDP.toReal; split_ifs <;> norm_num
    have hp : (0 : ℝ) ≤ (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (πr Γ w hw j σ : ℕ)) := by positivity
    calc _ ≤ (Bs (gImg Γ) : ℝ) ^ ((Γ.T j).m - 1 - (πr Γ w hw j σ : ℕ)) * 1 :=
          mul_le_mul_of_nonneg_left h01 hp
      _ = _ := mul_one _
  rw [← Ei_eq] at h
  exact_mod_cast h

theorem lprof_le (w : List Bool) (hw : validV (gImg Γ) w = true) :
    ∀ j τ, j < nP (gImg Γ) → ((lprof Γ (Xof Γ w)).getD j []).getD τ 0 ≤ Ei (gImg Γ) j := by
  intro j τ hj
  rw [nP_gImg] at hj
  have e : (lprof Γ (Xof Γ w)).getD j [] = List.ofFn (Xof Γ w ⟨j, hj⟩) := by
    simp [lprof, List.getD_eq_getElem?_getD, hj]
  rw [e]
  rcases lt_or_ge τ (Γ.T ⟨j, hj⟩).m with hτ | hτ
  · rw [List.getD_eq_getElem _ _ (by simpa using hτ), List.getElem_ofFn]
    exact Xof_le Γ w hw ⟨j, hj⟩ ⟨τ, hτ⟩
  · rw [List.getD_eq_default _ _ (by simpa using hτ)]; exact Nat.zero_le _

end

end ProperEqExtensive.PLSA


-- ===== MainE =====

namespace ProperEqExtensive.PLSA

open ProperEqExtensive ProperEqExtensive.PLSM

section
variable (Γ : EFG)

theorem Phit_eq (w : List Bool) :
    Phit (gImg Γ) (xProf (gImg Γ) w) =
      ((List.range (nP (gImg Γ))).map fun k =>
        Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ (Xof Γ w)) (lprof Γ (Xof Γ (v0 Γ))) (k + 1)) k -
          Ut (gImg Γ) (hyb (gImg Γ) (lprof Γ (Xof Γ w)) (lprof Γ (Xof Γ (v0 Γ))) k) k).sum := by
  unfold Phit
  simp only
  rw [(base_valid Γ).2.2, xProf_eq, xProf_eq]

theorem Phit_bound (w : List Bool) (hw : validV (gImg Γ) w = true) :
    |Phit (gImg Γ) (xProf (gImg Γ) w)| < (Cst (gImg Γ) : ℤ) := by
  rw [Phit_eq]
  exact hsum_bound _ _ _ (lprof_le Γ w hw) (lprof_le Γ (v0 Γ) (base_valid Γ).2.1)

theorem Vv_val (w : List Bool) (hw : validV (gImg Γ) w = true) :
    bitsVal (Vv (gImg Γ) w) = ((Cst (gImg Γ) : ℤ) - Phit (gImg Γ) (xProf (gImg Γ) w)).toNat ∧
    ((Cst (gImg Γ) : ℤ) - Phit (gImg Γ) (xProf (gImg Γ) w)).toNat < 2 * Cst (gImg Γ) := by
  have hb := abs_lt.1 (Phit_bound Γ w hw)
  have hlt : ((Cst (gImg Γ) : ℤ) - Phit (gImg Γ) (xProf (gImg Γ) w)).toNat < 2 * Cst (gImg Γ) := by
    omega
  refine ⟨?_, hlt⟩
  unfold Vv; rw [if_pos hw]
  exact bitsVal_bitsN _ _ (by have := Cst_lt (gImg Γ); omega)

theorem Phit_diff (hΓ : Γ.IsPotential) (v : List Bool) (hlen : v.length = Nb (gImg Γ))
    (hv : validV (gImg Γ) v = true) (i : Fin Γ.n) :
    Phit (gImg Γ) (xProf (gImg Γ) (replB (gImg Γ) v i (goodI (gImg Γ) v i))) -
      Phit (gImg Γ) (xProf (gImg Γ) v) =
    Ut (gImg Γ) (xProf (gImg Γ) (replB (gImg Γ) v i (goodI (gImg Γ) v i))) i -
      Ut (gImg Γ) (xProf (gImg Γ) v) i := by
  obtain ⟨-, hv', hoth, -⟩ := good_replace Γ v hlen hv i
  rw [Phit_eq, Phit_eq, xProf_eq, xProf_eq]
  refine hybrid_potential Γ hΓ (cT Γ) (Xof Γ v) _ (Xof Γ (v0 Γ)) (realizes_valid Γ v hv)
    (realizes_valid Γ _ hv') (realizes_valid Γ _ (base_valid Γ).2.1) i ?_
  intro j hj
  funext τ
  unfold Xof
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(hoth j hj σ).1, (hoth j hj σ).2]

/-- a LocalOpt solution is a valid vertex at which no player improves. -/
theorem lo_char (hΓ : Γ.IsPotential) (v : List Bool) (hlen : v.length = Nb (gImg Γ))
    (hle : bitsVal (Vv (gImg Γ) v) ≤ bitsVal (Vv (gImg Γ) (Sv (gImg Γ) v))) :
    validV (gImg Γ) v = true ∧ ∀ i : Fin Γ.n, improves (gImg Γ) v i = false := by
  by_cases hv : validV (gImg Γ) v = true
  · refine ⟨hv, ?_⟩
    unfold Sv at hle
    rw [if_pos hv] at hle
    cases hf : (List.range (nP (gImg Γ))).find? (improves (gImg Γ) v) with
    | none =>
      intro i
      have := List.find?_eq_none.1 hf i (List.mem_range.2 (by rw [nP_gImg]; exact i.2))
      simpa using this
    | some i =>
      exfalso
      rw [hf] at hle
      have hi : improves (gImg Γ) v i = true := List.find?_some hf
      have hir : i < Γ.n := by
        have := List.mem_range.1 (List.mem_of_find?_eq_some hf); rwa [nP_gImg] at this
      obtain ⟨-, hv', -, -⟩ := good_replace Γ v hlen hv ⟨i, hir⟩
      have h1 := Vv_val Γ v hv
      have h2 := Vv_val Γ _ hv'
      have hd := Phit_diff Γ hΓ v hlen hv ⟨i, hir⟩
      have hb2 := abs_lt.1 (Phit_bound Γ _ hv')
      simp only [Fin.val_mk] at hd h2 hb2
      unfold improves at hi
      rw [decide_eq_true_iff] at hi
      rw [h1.1, h2.1] at hle
      omega
  · exfalso
    have hS : Sv (gImg Γ) v = v0 Γ := by unfold Sv; rw [if_neg hv]; rfl
    have hV : Vv (gImg Γ) v = List.replicate (Nb (gImg Γ)) true := by unfold Vv; rw [if_neg hv]
    rw [hS, hV, bitsVal_true, (Vv_val Γ (v0 Γ) (base_valid Γ).2.1).1] at hle
    have := (Vv_val Γ (v0 Γ) (base_valid Γ).2.1).2
    have := Cst_lt (gImg Γ)
    omega

end

end ProperEqExtensive.PLSA


-- ===== MainG =====

namespace ProperEqExtensive.PLSA

open ProperEqExtensive ProperEqExtensive.PLSM AMRangeAvoid.Characterization

theorem plsalg_correct_pf (Γ : EFG) (hΓ : Γ.IsPotential) (r : List Bool) :
    (∀ w : List Bool, w.length = NF (Γ.enc ++ r) →
      (SF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r) ∧
      (VF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r)) ∧
    ∀ v : List Bool, v.length = NF (Γ.enc ++ r) →
      bitsVal (VF (tupleCode [Γ.enc ++ r, v])) ≤
        bitsVal (VF (tupleCode [Γ.enc ++ r, SF (tupleCode [Γ.enc ++ r, v])])) →
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
        ansF (Γ.enc ++ r) (encBits v) = Γ.encProfile xq ∧ Γ.IsNFProperEqPoint (Γ.ofRat xq) := by
  have hG : parseG (Γ.enc ++ r) = gImg Γ := parseG_spec Γ r
  have hN : NF (Γ.enc ++ r) = Nb (gImg Γ) := by unfold NF; rw [hG]
  refine ⟨fun w hw => ?_, fun v hv hle => ?_⟩
  · rw [SF_tuple, VF_tuple, hG, hN]
    rw [hN] at hw
    exact ⟨Sv_len _ _ hw, Vv_len _ _⟩
  · rw [hN] at hv
    rw [SF_tuple, VF_tuple, VF_tuple, hG] at hle
    obtain ⟨hval, hnoimp⟩ := lo_char Γ hΓ v hv hle
    set σ0 : ∀ i : Fin Γ.n, Fin (Γ.T i).m :=
      fun i => (πr Γ v hval i).symm ⟨0, Fin.pos (Γ.T i).root⟩ with hσ0
    have h0 : ∀ i : Fin Γ.n, rk (gImg Γ) v i (σ0 i) = 0 := by
      intro i
      rw [← πr_val Γ v hval i, hσ0, Equiv.apply_symm_apply]
    refine ⟨fun i τ => if rowB Γ v i (σ0 i) τ then (1 : ℚ) else 0, ?_, ?_⟩
    · rw [ansF_encBits, hG]
      exact decodeAns_eq Γ v hval σ0 h0
    · have := nf_valid Γ v hv hval hnoimp
      convert this using 2 with i
      funext τ
      simp only [EFG.ofRat, TFDP.toReal, hσ0]
      split_ifs <;> simp

end ProperEqExtensive.PLSA

open ProperEqExtensive ProperEqExtensive.PLSA AMRangeAvoid.Characterization in
theorem solution (Γ : EFG) (hΓ : Γ.IsPotential) (r : List Bool) :
    (∀ w : List Bool, w.length = NF (Γ.enc ++ r) →
      (SF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r) ∧
      (VF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r)) ∧
    ∀ v : List Bool, v.length = NF (Γ.enc ++ r) →
      bitsVal (VF (tupleCode [Γ.enc ++ r, v])) ≤
        bitsVal (VF (tupleCode [Γ.enc ++ r, SF (tupleCode [Γ.enc ++ r, v])])) →
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
        ansF (Γ.enc ++ r) (encBits v) = Γ.encProfile xq ∧ Γ.IsNFProperEqPoint (Γ.ofRat xq) :=
  ProperEqExtensive.PLSA.plsalg_correct_pf Γ hΓ r
