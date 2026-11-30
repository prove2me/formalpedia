-- Prove2me | Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
-- name    : Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:52:57.241676+00:00
-- url     : https://prove2.me/theorems/79da14f7-cf9e-5804-a8e0-e2e615fbc691
-- title:
--   Coeff Subst Eq Sum
-- statement:
--   Definitions and structural lemmas for Coeff Subst Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
def Tends (V : VF C) (s : ℕ → C) (x : C) : Prop := ∀ w : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0, V.Ge w (x - s n)
theorem ge_zero_lemma (w : ℝ) : V.Ge w (0 : C) := by
  show (w : WithTop ℝ) ≤ V.v 0
  rw [AddValuation.map_zero]
  exact le_top
theorem ge_add_lemma_2 {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a + b) := by
  show (w : WithTop ℝ) ≤ V.v (a + b)
  exact le_trans (le_min ha hb) (AddValuation.map_add V.v a b)
theorem ge_neg_lemma_3 {w : ℝ} {a : C} (ha : V.Ge w a) : V.Ge w (-a) := by
  show (w : WithTop ℝ) ≤ V.v (-a)
  rw [AddValuation.map_neg]
  exact ha
theorem ge_sub_lemma_4 {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a - b) := by
  rw [sub_eq_add_neg]
  exact ge_add_lemma_2 ha (ge_neg_lemma_3 hb)
theorem ge_mono_lemma_5 {w w' : ℝ} {a : C} (h : w' ≤ w) (ha : V.Ge w a) : V.Ge w' a := by
  show (w' : WithTop ℝ) ≤ V.v a
  exact le_trans (WithTop.coe_le_coe.mpr h) ha
theorem ge_mul_lemma_6 {w w' : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w' b) :
    V.Ge (w + w') (a * b) := by
  show ((w + w' : ℝ) : WithTop ℝ) ≤ V.v (a * b)
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add ha hb
theorem exists_ge (x : C) : ∃ K : ℝ, V.Ge K x := by
  show ∃ K : ℝ, ((K : WithTop ℝ) ≤ V.v x)
  generalize V.v x = t
  induction t using WithTop.recTopCoe with
  | top => exact ⟨0, le_top⟩
  | coe r => exact ⟨r, le_rfl⟩
theorem tends_const (x : C) : Tends V (fun _ => x) x := by
  intro w
  refine ⟨0, fun n _ => ?_⟩
  show V.Ge w (x - x)
  rw [sub_self]
  exact ge_zero_lemma w
theorem Tends.add {s t : ℕ → C} {x y : C} (hs : Tends V s x) (ht : Tends V t y) :
    Tends V (fun n => s n + t n) (x + y) := by
  intro w
  obtain ⟨n1, h1⟩ := hs w
  obtain ⟨n2, h2⟩ := ht w
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have e : x + y - (s n + t n) = (x - s n) + (y - t n) := by ring
  show V.Ge w (x + y - (s n + t n))
  rw [e]
  exact ge_add_lemma_2 (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))
theorem Tends.mul {s t : ℕ → C} {x y : C} (hs : Tends V s x) (ht : Tends V t y) :
    Tends V (fun n => s n * t n) (x * y) := by
  obtain ⟨Kx, hKx⟩ := exists_ge (V := V) x
  obtain ⟨Ky, hKy⟩ := exists_ge (V := V) y
  intro w
  obtain ⟨n1, h1⟩ := hs (w + |Kx| + |Ky| + |w|)
  obtain ⟨n2, h2⟩ := ht (w + |Kx| + |Ky| + |w|)
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have a1 := h1 n (le_of_max_le_left hn)
  have a2 := h2 n (le_of_max_le_right hn)
  have e : x * y - s n * t n = x * (y - t n) + (x - s n) * y - (x - s n) * (y - t n) := by ring
  show V.Ge w (x * y - s n * t n)
  rw [e]
  have k1 := neg_abs_le Kx
  have k2 := neg_abs_le Ky
  have k3 := neg_abs_le w
  have k4 := abs_nonneg Kx
  have k5 := abs_nonneg Ky
  have k6 := abs_nonneg w
  refine ge_sub_lemma_4 (ge_add_lemma_2 ?_ ?_) ?_
  · exact ge_mono_lemma_5 (by linarith) (ge_mul_lemma_6 hKx a2)
  · exact ge_mono_lemma_5 (by linarith) (ge_mul_lemma_6 a1 hKy)
  · exact ge_mono_lemma_5 (by linarith) (ge_mul_lemma_6 a1 a2)
theorem Tends.sum {ι : Type} (S : Finset ι) {s : ι → ℕ → C} {x : ι → C}
    (h : ∀ i ∈ S, Tends V (s i) (x i)) : Tends V (fun n => ∑ i ∈ S, s i n) (∑ i ∈ S, x i) := by
  classical
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact tends_const (V := V) 0
  · intro i S hi ih h
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Seq
section Ser
variable {C : Type} [Field C] {V : VF C} {σ : Type}
def TendsS (V : VF C) (f : ℕ → MvPowerSeries σ C) (g : MvPowerSeries σ C) : Prop :=
  ∀ μ, Tends V (fun n => coeff μ (f n)) (coeff μ g)
theorem TendsS.const (g : MvPowerSeries σ C) : TendsS V (fun _ => g) g := by
  intro μ
  exact tends_const _
theorem TendsS.mul {f g : ℕ → MvPowerSeries σ C} {F G : MvPowerSeries σ C} (hf : TendsS V f F)
    (hg : TendsS V g G) : TendsS V (fun n => f n * g n) (F * G) := by
  classical
  intro μ
  have key := Tends.sum (V := V) (Finset.HasAntidiagonal.antidiagonal μ)
    (s := fun p n => coeff p.1 (f n) * coeff p.2 (g n)) (x := fun p => coeff p.1 F * coeff p.2 G)
    (fun p _ => (hf p.1).mul (hg p.2))
  simpa only [MvPowerSeries.coeff_mul] using key
theorem TendsS.prod {ι : Type} (S : Finset ι) {f : ι → ℕ → MvPowerSeries σ C} {F : ι → MvPowerSeries σ C}
    (h : ∀ i ∈ S, TendsS V (f i) (F i)) : TendsS V (fun n => ∏ i ∈ S, f i n) (∏ i ∈ S, F i) := by
  classical
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa only [Finset.prod_empty] using TendsS.const (V := V) (1 : MvPowerSeries σ C)
  · intro i S hi ih h
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
def Ord (k : ℕ) (f : MvPowerSeries σ C) : Prop := ∀ μ : σ →₀ ℕ, Finsupp.degree μ < k → coeff μ f = 0
theorem Ord.mul {k k' : ℕ} {f g : MvPowerSeries σ C} (hf : Ord k f) (hg : Ord k' g) : Ord (k + k') (f * g) := by
  classical
  intro μ hμ
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hd : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree μ := by
    rw [← hp, map_add]
  by_cases h1 : Finsupp.degree p.1 < k
  · rw [hf p.1 h1, zero_mul]
  · have h2 : Finsupp.degree p.2 < k' := by omega
    rw [hg p.2 h2, mul_zero]
theorem Ord.one : Ord 0 (1 : MvPowerSeries σ C) := by
  intro μ h
  exact absurd h (Nat.not_lt_zero _)
theorem Ord.prod {ι : Type} (S : Finset ι) {k : ι → ℕ} {f : ι → MvPowerSeries σ C}
    (h : ∀ i ∈ S, Ord (k i) (f i)) : Ord (∑ i ∈ S, k i) (∏ i ∈ S, f i) := by
  classical
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.prod_empty]
    exact Ord.one
  · intro i S hi ih h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Ser
end RowTiePE0
end Formalism.L2.FormalSeriesBounds


