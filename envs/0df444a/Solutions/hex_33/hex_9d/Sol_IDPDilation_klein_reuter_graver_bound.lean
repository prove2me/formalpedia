-- Prove2me | solution 1 for IDPDilation.klein_reuter_graver_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:11:50.299207+00:00
-- url     : https://prove2.me/submissions/0dd27e8f-7b5e-4c56-995a-cd21738de0c0

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Theorems.hex_f9.hex_19.Thm_IDPDilation_dual_treedepth_graver_bound
import Theorems.hex_87.hex_23.Thm_IDPDilation_lemma_25

open Matrix

namespace IDPDilation.KRAux

def Conf {τ : Type} (g y : τ → ℤ) : Prop := ∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|

theorem confj_iff (a b : ℤ) : (0 ≤ a * b ∧ |a| ≤ |b|) ↔
    ((0 ≤ b → 0 ≤ a ∧ a ≤ b) ∧ (b ≤ 0 → b ≤ a ∧ a ≤ 0)) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    constructor
    · rintro ⟨_, h⟩; exact ⟨fun _ => ⟨ha, h⟩, fun h' => ⟨by omega, by omega⟩⟩
    · rintro ⟨h1, _⟩; exact ⟨mul_nonneg ha hb, (h1 hb).2⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    constructor
    · rintro ⟨h0, h⟩
      have : a = 0 ∨ b = 0 := by
        rcases eq_or_lt_of_le ha with h1 | h1
        · exact Or.inl h1.symm
        · right; nlinarith
      rcases this with h1 | h1 <;> subst h1 <;> omega
    · rintro ⟨_, h2⟩; have := (h2 hb).2; constructor <;> nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    constructor
    · rintro ⟨h0, h⟩
      have : a = 0 ∨ b = 0 := by
        rcases eq_or_lt_of_le ha with h1 | h1
        · exact Or.inl h1
        · right; nlinarith
      rcases this with h1 | h1 <;> subst h1 <;> omega
    · rintro ⟨h1, _⟩; have := (h1 hb).1; constructor <;> nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    constructor
    · rintro ⟨_, h⟩; exact ⟨fun h' => ⟨by omega, by omega⟩, fun _ => ⟨by omega, ha⟩⟩
    · rintro ⟨_, h2⟩; exact ⟨mul_nonneg_of_nonpos_of_nonpos ha hb, by have := (h2 hb).1; omega⟩

theorem conf_iff {τ : Type} (g y : τ → ℤ) : Conf g y ↔
    ∀ j, (0 ≤ y j → 0 ≤ g j ∧ g j ≤ y j) ∧ (y j ≤ 0 → y j ≤ g j ∧ g j ≤ 0) :=
  forall_congr' fun j => confj_iff _ _

theorem conf_trans {τ : Type} {g h y : τ → ℤ} (h1 : Conf g h) (h2 : Conf h y) : Conf g y := by
  rw [conf_iff] at *
  intro j
  obtain ⟨a1, a2⟩ := h1 j
  obtain ⟨b1, b2⟩ := h2 j
  constructor
  · intro hy
    obtain ⟨c1, c2⟩ := b1 hy
    obtain ⟨d1, d2⟩ := a1 c1
    exact ⟨d1, d2.trans c2⟩
  · intro hy
    obtain ⟨c1, c2⟩ := b2 hy
    obtain ⟨d1, d2⟩ := a2 c2
    exact ⟨c1.trans d1, d2⟩

theorem conf_sub {τ : Type} {g y : τ → ℤ} (h : Conf g y) : Conf (y - g) y := by
  rw [conf_iff] at *
  intro j
  obtain ⟨a1, a2⟩ := h j
  simp only [Pi.sub_apply]
  constructor
  · intro hy; have := a1 hy; constructor <;> omega
  · intro hy; have := a2 hy; constructor <;> omega

theorem conf_abs_sub {τ : Type} {g y : τ → ℤ} (h : Conf g y) (j : τ) :
    |y j - g j| = |y j| - |g j| := by
  rw [conf_iff] at h
  obtain ⟨a1, a2⟩ := h j
  rcases le_total 0 (y j) with hy | hy
  · obtain ⟨c1, c2⟩ := a1 hy
    rw [abs_of_nonneg hy, abs_of_nonneg c1, abs_of_nonneg (by omega)]
  · obtain ⟨c1, c2⟩ := a2 hy
    rw [abs_of_nonpos hy, abs_of_nonpos c2, abs_of_nonpos (by omega)]; ring

theorem conf_self {τ : Type} (y : τ → ℤ) : Conf y y := fun j => ⟨mul_self_nonneg _, le_rfl⟩

/-- a sub-sum of a conformal decomposition is conformal -/
theorem conf_subsum {ι τ : Type} [Fintype ι] (σ : ι → τ → ℤ) (y : τ → ℤ)
    (hσ : ∀ a, Conf (σ a) y) (hsum : ∑ a, σ a = y) (T : Finset ι) :
    Conf (∑ a ∈ T, σ a) y := by
  have hs : ∀ j, ∑ a, σ a j = y j := fun j => by
    rw [← hsum, Finset.sum_apply]
  rw [conf_iff]
  intro j
  simp only [Finset.sum_apply]
  constructor
  · intro hy
    have hnn : ∀ a, 0 ≤ σ a j := fun a => (((conf_iff _ _).1 (hσ a) j).1 hy).1
    refine ⟨Finset.sum_nonneg fun a _ => hnn a, ?_⟩
    rw [← hs j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hnn a
  · intro hy
    have hnp : ∀ a, σ a j ≤ 0 := fun a => (((conf_iff _ _).1 (hσ a) j).2 hy).2
    refine ⟨?_, Finset.sum_nonpos fun a _ => hnp a⟩
    rw [← hs j]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (f := fun a => -σ a j) fun a _ _ => by have := hnp a; omega
    simp only [Finset.sum_neg_distrib] at this
    omega

theorem conf_sum_abs {ι τ : Type} [Fintype ι] (σ : ι → τ → ℤ) (y : τ → ℤ)
    (hσ : ∀ a, Conf (σ a) y) (hsum : ∑ a, σ a = y) (j : τ) :
    ∑ a, |σ a j| = |y j| := by
  have hs : ∑ a, σ a j = y j := by rw [← hsum, Finset.sum_apply]
  rcases le_total 0 (y j) with hy | hy
  · have hnn : ∀ a, 0 ≤ σ a j := fun a => (((conf_iff _ _).1 (hσ a) j).1 hy).1
    rw [abs_of_nonneg hy, ← hs]
    exact Finset.sum_congr rfl fun a _ => abs_of_nonneg (hnn a)
  · have hnp : ∀ a, σ a j ≤ 0 := fun a => (((conf_iff _ _).1 (hσ a) j).2 hy).2
    rw [abs_of_nonpos hy, ← hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => abs_of_nonpos (hnp a)

/-- strong induction: from single bounded conformal kernel pieces to full decompositions -/
theorem decomp_of_piece {ρ τ : Type} [Fintype ρ] [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℤ)
    (hP : ∀ y : τ → ℤ, A *ᵥ y = 0 → y ≠ 0 →
      ∃ g : τ → ℤ, g ≠ 0 ∧ A *ᵥ g = 0 ∧ Conf g y ∧ ∀ j, |g j| ≤ U) :
    ∀ y : τ → ℤ, A *ᵥ y = 0 → ∃ M : ℕ, ∃ σ : Fin M → τ → ℤ,
      (∀ a, σ a ≠ 0 ∧ A *ᵥ σ a = 0 ∧ Conf (σ a) y ∧ ∀ j, |σ a j| ≤ U) ∧ ∑ a, σ a = y := by
  suffices H : ∀ n : ℕ, ∀ y : τ → ℤ, ∑ j, (y j).natAbs ≤ n → A *ᵥ y = 0 →
      ∃ M : ℕ, ∃ σ : Fin M → τ → ℤ,
      (∀ a, σ a ≠ 0 ∧ A *ᵥ σ a = 0 ∧ Conf (σ a) y ∧ ∀ j, |σ a j| ≤ U) ∧ ∑ a, σ a = y from
    fun y hy => H _ y le_rfl hy
  intro n
  induction n with
  | zero =>
    intro y hy _
    have : y = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hy)) j (Finset.mem_univ _)
      simpa using this
    subst this
    exact ⟨0, Fin.elim0, fun a => a.elim0, by simp⟩
  | succ n ih =>
    intro y hy hAy
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, Fin.elim0, fun a => a.elim0, by simp⟩
    obtain ⟨g, hg0, hAg, hgc, hgU⟩ := hP y hAy hy0
    have hlt : ∑ j, (y j - g j).natAbs < ∑ j, (y j).natAbs := by
      have hle : ∀ j, (y j - g j).natAbs ≤ (y j).natAbs := by
        intro j
        have := conf_abs_sub hgc j
        have h2 : (0 : ℤ) ≤ |g j| := abs_nonneg _
        have : ((y j - g j).natAbs : ℤ) ≤ ((y j).natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs]; omega
        exact_mod_cast this
      obtain ⟨j0, hj0⟩ : ∃ j, g j ≠ 0 := by
        by_contra h; push Not at h; exact hg0 (funext h)
      refine Finset.sum_lt_sum (fun j _ => hle j) ⟨j0, Finset.mem_univ _, ?_⟩
      have := conf_abs_sub hgc j0
      have h2 : (0 : ℤ) < |g j0| := abs_pos.2 hj0
      have : ((y j0 - g j0).natAbs : ℤ) < ((y j0).natAbs : ℤ) := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs]; omega
      exact_mod_cast this
    obtain ⟨M, σ, hσ, hsum⟩ := ih (y - g) (by
      have := hlt; simp only [Pi.sub_apply]; omega) (by rw [Matrix.mulVec_sub, hAy, hAg, sub_zero])
    refine ⟨M + 1, Fin.cons g σ, ?_, ?_⟩
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simp only [Fin.cons_zero]; exact ⟨hg0, hAg, hgc, hgU⟩
      · simp only [Fin.cons_succ]
        obtain ⟨h1, h2, h3, h4⟩ := hσ a
        exact ⟨h1, h2, conf_trans h3 (conf_sub hgc), h4⟩
    · rw [Fin.sum_cons, hsum]; abel

end IDPDilation.KRAux

open Matrix

namespace IDPDilation.KRAux

section
variable {ρ τ : Type} [DecidableEq τ]

theorem td_zero_aux (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    d = 0 → S = ∅ := by
  induction h with
  | empty d => intro _; rfl
  | split d S T _ hS _ _ _ _ ihS _ =>
    intro hd; exact absurd (ihS hd) hS.ne_empty
  | remove d S i _ _ _ => intro hd; omega

theorem td_zero (B : Matrix τ ρ ℤ) {S : Finset τ} (h : DualTDLe B 0 S) : S = ∅ :=
  td_zero_aux B h rfl

theorem td_succ (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    DualTDLe B (d + 1) S := by
  induction h with
  | empty d => exact .empty _
  | split d S T hd hS hT hsep _ _ ihS ihT => exact .split _ S T hd hS hT hsep ihS ihT
  | remove d S i hi _ ih => exact .remove _ S i hi ih

theorem td_mono (B : Matrix τ ρ ℤ) {d d' : ℕ} {S : Finset τ} (h : DualTDLe B d S)
    (hd : d ≤ d') : DualTDLe B d' S := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction c with
  | zero => simpa using h
  | succ c ih => rw [← add_assoc]; exact td_succ B (ih (by omega))

theorem td_add (B : Matrix τ ρ ℤ) {e : ℕ} {S : Finset τ} (h : DualTDLe B e S)
    (R : Finset τ) : DualTDLe B (e + R.card) (R ∪ S) := by
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert a R ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.insert_union, ← add_assoc]
    by_cases haS : a ∈ R ∪ S
    · rw [Finset.insert_eq_of_mem haS]; exact td_succ B ih
    · exact .remove _ _ a haS ih

def Sep (B : Matrix τ ρ ℤ) (p q : Finset τ × Finset τ) : Prop :=
  ∀ j ∈ p.1 ∪ p.2, ∀ j' ∈ q.1 ∪ q.2, ∀ a, B j a = 0 ∨ B j' a = 0

theorem td_decomp_aux (B : Matrix τ ρ ℤ) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    ∀ e, d = e + 1 → ∃ L : List (Finset τ × Finset τ),
      (∀ p ∈ L, p.1.card ≤ 1 ∧ DualTDLe B e p.2 ∧ p.1 ∪ p.2 ⊆ S) ∧
      (∀ j ∈ S, ∃ p ∈ L, j ∈ p.1 ∪ p.2) ∧ L.Pairwise (Sep B) := by
  induction h with
  | empty d =>
    intro e _
    exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
  | split d S T _ _ _ hsep _ _ ihS ihT =>
    intro e he
    obtain ⟨L1, h1, c1, p1⟩ := ihS e he
    obtain ⟨L2, h2, c2, p2⟩ := ihT e he
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, b, c⟩ := h1 p hp
        exact ⟨a, b, c.trans Finset.subset_union_left⟩
      · obtain ⟨a, b, c⟩ := h2 p hp
        exact ⟨a, b, c.trans Finset.subset_union_right⟩
    · intro j hj
      rcases Finset.mem_union.1 hj with hj | hj
      · obtain ⟨p, hp, hjp⟩ := c1 j hj; exact ⟨p, List.mem_append_left _ hp, hjp⟩
      · obtain ⟨p, hp, hjp⟩ := c2 j hj; exact ⟨p, List.mem_append_right _ hp, hjp⟩
    · rw [List.pairwise_append]
      refine ⟨p1, p2, ?_⟩
      intro p hp q hq j hj j' hj' a
      exact hsep j ((h1 p hp).2.2 hj) j' ((h2 q hq).2.2 hj') a
  | remove d S i _ hS _ =>
    intro e he
    have hde : d = e := by omega
    subst hde
    refine ⟨[({i}, S)], ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨by simp, hS, ?_⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hx
    · intro j hj
      refine ⟨({i}, S), List.mem_singleton_self _, ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp
      · simp [hj]
    · exact List.pairwise_singleton _ _

end

end IDPDilation.KRAux

namespace IDPDilation.KRAux

theorem td_supp_mono {ρ τ : Type} [DecidableEq τ] (B B' : Matrix τ ρ ℤ)
    (hB : ∀ j a, B j a = 0 → B' j a = 0) {d : ℕ} {S : Finset τ} (h : DualTDLe B d S) :
    DualTDLe B' d S := by
  induction h with
  | empty d => exact .empty _
  | split d S T hd hS hT hsep _ _ ihS ihT =>
    refine .split _ S T hd hS hT ?_ ihS ihT
    intro i hi i' hi' j
    rcases hsep i hi i' hi' j with h | h
    · exact Or.inl (hB _ _ h)
    · exact Or.inr (hB _ _ h)
  | remove d S i hi _ ih => exact .remove _ S i hi ih

end IDPDilation.KRAux

open Matrix

namespace IDPDilation.KRAux

theorem card_le_rank {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ] (A : Matrix ρ τ ℤ)
    (R : Finset τ) (hz : ∀ i j, j ∉ R → A i j = 0) (s : Set ρ)
    (hs : LinearIndepOn ℝ (fun i j => (A i j : ℝ)) s) : s.ncard ≤ R.card := by
  classical
  let w : ρ → (R → ℝ) := fun i j => (A i j.1 : ℝ)
  let g : (R → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    { toFun := fun u j => if h : j ∈ R then u ⟨j, h⟩ else 0
      map_add' := by intro u u'; funext j; by_cases h : j ∈ R <;> simp [h]
      map_smul' := by intro c u; funext j; by_cases h : j ∈ R <;> simp [h] }
  have hv : (fun i j => (A i j : ℝ)) = fun i => g (w i) := by
    funext i j
    by_cases h : j ∈ R
    · simp [g, w, h]
    · simp [g, w, h, hz i j h]
  have hw : LinearIndepOn ℝ w s := by
    rw [hv] at hs
    exact LinearIndependent.of_comp g hs
  have := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := R → ℝ)
    (b := fun x : s => w x) hw
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa [Module.finrank_fintype_fun_eq_card] using this

theorem ker_of_maximal {ρ τ : Type} [Fintype ρ] [Fintype τ] (A : Matrix ρ τ ℤ) (s : Set ρ)
    (hsmax : ∀ i ∉ s, ∃ a : ℝ, a ≠ 0 ∧ a • (fun j => (A i j : ℝ)) ∈
      Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' s))
    (v : τ → ℤ) (hv : ∀ t ∈ s, (A *ᵥ v) t = 0) : A *ᵥ v = 0 := by
  funext i
  let L : (τ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ j, u j * (v j : ℝ)
      map_add' := by intro u u'; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c u; simp [Finset.mul_sum, mul_assoc] }
  have hspan : Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' s) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk]
    have := hv t ht
    simp only [mulVec, dotProduct] at this
    exact_mod_cast this
  have hmem : (fun j => (A i j : ℝ)) ∈ Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' s) := by
    by_cases hi : i ∈ s
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · obtain ⟨a, ha, hav⟩ := hsmax i hi
      have := Submodule.smul_mem _ a⁻¹ hav
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have h0 := hspan hmem
  simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk] at h0
  show (A *ᵥ v) i = 0
  simp only [mulVec, dotProduct]
  exact_mod_cast h0

theorem base_piece (Δ r : ℕ) {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ]
    [DecidableEq τ] (A : Matrix ρ τ ℤ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (R : Finset τ)
    (hR : R.card ≤ r) (hz : ∀ i j, j ∉ R → A i j = 0) (y : τ → ℤ) (hy : A *ᵥ y = 0)
    (hy0 : y ≠ 0) : ∃ g : τ → ℤ, g ≠ 0 ∧ A *ᵥ g = 0 ∧ Conf g y ∧
      ∀ j, |g j| ≤ (((2 * Δ + 1) ^ (2 ^ r - 1) : ℕ) : ℤ) := by
  classical
  obtain ⟨s, hsli, hsmax⟩ := exists_maximal_linearIndepOn ℝ (fun i j => (A i j : ℝ))
  set F := s.toFinset
  have hF : F.card ≤ r := by
    have := card_le_rank A R hz s hsli
    have h2 : s.ncard = F.card := by
      rw [Set.ncard_eq_toFinset_card']
    omega
  have hTD : DualTDLe A F.card F := by
    have := td_add A (DualTDLe.empty 0) F
    simpa using this
  obtain ⟨gs, hgs, hsum⟩ := dual_treedepth_graver_bound A Δ hA F.card F hTD y
    (fun i _ => by rw [hy]; rfl)
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ gs, g ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (hsum ▸ List.sum_eq_zero h)
  obtain ⟨hgk, hgc, hgb⟩ := hgs g hg
  refine ⟨g, hg0, ker_of_maximal A s hsmax g (fun t ht => hgk t (by simpa [F] using ht)),
    hgc, fun j => ?_⟩
  refine le_trans (Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)) (hgb.trans ?_)
  have h1 : 2 ^ F.card - 1 ≤ 2 ^ r - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hF) 1
  exact_mod_cast Nat.pow_le_pow_right (by omega) h1

end IDPDilation.KRAux

namespace IDPDilation.KRAux

theorem part_select {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    (enc : ι → C) (xs : C → ℕ)
    (hxs : ∀ κ, xs κ ≤ (Finset.univ.filter (fun a => enc a = κ)).card) :
    ∃ T : Finset ι, ∀ κ, (T.filter (fun a => enc a = κ)).card = xs κ := by
  choose S hS hSc using fun κ => Finset.exists_subset_card_eq (hxs κ)
  refine ⟨Finset.univ.biUnion S, fun κ => ?_⟩
  have : (Finset.univ.biUnion S).filter (fun a => enc a = κ) = S κ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨κ', ha⟩, he⟩
      have := (Finset.mem_filter.1 (hS κ' ha)).2
      rw [← he, this]; exact ha
    · intro ha
      exact ⟨⟨κ, ha⟩, (Finset.mem_filter.1 (hS κ ha)).2⟩
  rw [this, hSc]

theorem sum_enc {ι C : Type} [Fintype C] [DecidableEq C] (enc : ι → C) (T : Finset ι)
    (f : C → ℤ) : ∑ b ∈ T, f (enc b) = ∑ κ, ((T.filter (fun a => enc a = κ)).card : ℤ) * f κ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.univ) (g := enc)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f κ) (fun b hb => by rw [(Finset.mem_filter.1 hb).2]),
    Finset.sum_const, nsmul_eq_mul]

theorem block_select {τ : Type} (K N k m : ℕ) (eR : Fin m → τ)
    (bs : Fin k → Fin m → ℤ) (v' : Fin m → ℤ) (j0 : Fin k)
    (h25 : ∀ x : (Fin m → Fin (2 * K + 1)) → ℕ, ∑ κ, x κ = k * N →
        (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - K) = v' i) →
        ∃ xs : Fin k → (Fin m → Fin (2 * K + 1)) → ℕ, (∀ κ, ∑ l, xs l κ = x κ) ∧
          ∀ l, ∑ κ, xs l κ = N ∧ ∀ i, ∑ κ, (xs l κ : ℤ) * ((κ i : ℤ) - K) = bs l i)
    (M : ℕ) (σ : Fin M → τ → ℤ) (hM : M ≤ k * N) (hK : ∀ a j, |σ a j| ≤ K)
    (hv : ∀ i, ∑ a, σ a (eR i) = v' i) :
    (∀ i, ∑ l, bs l i = v' i) ∧
      ∃ T : Finset (Fin M), T.card ≤ N ∧ ∀ i, ∑ a ∈ T, σ a (eR i) = bs j0 i := by
  classical
  let ι := Fin M ⊕ Fin (k * N - M)
  let φ : ι → τ → ℤ := Sum.elim σ 0
  have hφK : ∀ b j, |φ b j| ≤ K := by
    intro b j
    cases b with
    | inl a => exact hK a j
    | inr c => simp [φ]
  let enc : ι → (Fin m → Fin (2 * K + 1)) := fun b i =>
    ⟨min ((φ b (eR i) + K).toNat) (2 * K), by omega⟩
  have hdec : ∀ b i, ((enc b i : ℕ) : ℤ) - K = φ b (eR i) := by
    intro b i
    have h := abs_le.1 (hφK b (eR i))
    simp only [enc]
    have h1 : ((φ b (eR i) + K).toNat : ℤ) = φ b (eR i) + K := Int.toNat_of_nonneg (by omega)
    have h2 : (φ b (eR i) + K).toNat ≤ 2 * K := by omega
    rw [min_eq_left h2, h1]; ring
  let x : (Fin m → Fin (2 * K + 1)) → ℕ := fun κ =>
    (Finset.univ.filter (fun a => enc a = κ)).card
  have hxtot : ∑ κ, x κ = k * N := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ι))
      (t := Finset.univ) (f := enc) (fun _ _ => Finset.mem_univ _)
    rw [← this, Finset.card_univ]
    simp [ι, Fintype.card_sum]; omega
  have hxsum : ∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - K) = v' i := by
    intro i
    have := sum_enc enc Finset.univ (fun κ => ((κ i : ℕ) : ℤ) - K)
    simp only [hdec] at this
    rw [← this, ← hv i]
    simp [φ, ι, Fintype.sum_sum_type]
  obtain ⟨xs, hxs1, hxs2⟩ := h25 x hxtot hxsum
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hxsum i]
    simp_rw [← (hxs2 _).2 i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.sum_mul, ← hxs1 κ]; push_cast; ring
  obtain ⟨T', hT'⟩ := part_select enc (xs j0) (fun κ => by
    show xs j0 κ ≤ x κ
    rw [← hxs1 κ]
    exact Finset.single_le_sum (f := fun l => xs l κ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j0))
  have hT'card : T'.card = N := by
    rw [Finset.card_eq_sum_card_fiberwise (s := T') (t := Finset.univ) (f := enc)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hT']
    exact (hxs2 j0).1
  have hT'sum : ∀ i, ∑ b ∈ T', φ b (eR i) = bs j0 i := by
    intro i
    have := sum_enc enc T' (fun κ => ((κ i : ℕ) : ℤ) - K)
    simp only [hdec] at this
    rw [this, ← (hxs2 j0).2 i]
    simp_rw [hT']
  refine ⟨Finset.univ.filter (fun a => Sum.inl a ∈ T'), ?_, fun i => ?_⟩
  · have : (Finset.univ.filter (fun a => Sum.inl a ∈ T')).card ≤ T'.card := by
      rw [← Finset.card_map Function.Embedding.inl]
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact ha
    omega
  · rw [← hT'sum i, Finset.sum_filter]
    have : ∑ b ∈ T', φ b (eR i) = ∑ b, if b ∈ T' then φ b (eR i) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext b; simp
    rw [this, Fintype.sum_sum_type]
    simp [φ]

end IDPDilation.KRAux

open Matrix

namespace IDPDilation.KRAux

def PieceP (Δ e r U : ℕ) : Prop :=
  ∀ {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ] (A : Matrix ρ τ ℤ),
    (∀ i j, |A i j| ≤ (Δ : ℤ)) → ∀ R S : Finset τ, R.card ≤ r →
    (∀ i j, j ∉ R → j ∉ S → A i j = 0) → DualTDLe A.transpose e S →
    ∀ y : τ → ℤ, A *ᵥ y = 0 → y ≠ 0 →
      ∃ g : τ → ℤ, g ≠ 0 ∧ A *ᵥ g = 0 ∧ Conf g y ∧ ∀ j, |g j| ≤ (U : ℤ)

theorem base (Δ r : ℕ) : PieceP Δ 0 r ((2 * Δ + 1) ^ (2 ^ r - 1)) := by
  intro ρ τ _ _ _ _ A hA R S hR hz hS y hy hy0
  have := td_zero _ hS
  subst this
  exact base_piece Δ r A hA R hR (fun i j hj => hz i j hj (Finset.notMem_empty j)) y hy hy0

theorem conf_zero {τ : Type} (y : τ → ℤ) : Conf 0 y := fun j => by simp

theorem step (Δ e : ℕ) (IH : ∀ r, ∃ U, PieceP Δ e r U) : ∀ r, ∃ U, PieceP Δ (e + 1) r U := by
  intro r
  obtain ⟨K, hK⟩ := IH (r + 1)
  choose Nf hNf _ hN25 using fun m : ℕ => lemma_25 m K
  refine ⟨(∑ m ∈ Finset.range (r + 1), Nf m) * K, ?_⟩
  intro ρ τ _ _ _ _ A hA R S hR hz hS y hy hy0
  classical
  have hNle : Nf R.card ≤ ∑ m ∈ Finset.range (r + 1), Nf m :=
    Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hNpos := hNf R.card
  suffices H : ∃ g : τ → ℤ, g ≠ 0 ∧ A *ᵥ g = 0 ∧ Conf g y ∧
      ∀ j, |g j| ≤ ((Nf R.card * K : ℕ) : ℤ) by
    obtain ⟨g, h1, h2, h3, h4⟩ := H
    refine ⟨g, h1, h2, h3, fun j => (h4 j).trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right K hNle
  have hKN : (K : ℤ) ≤ ((Nf R.card * K : ℕ) : ℤ) := by
    have : K ≤ Nf R.card * K := Nat.le_mul_of_pos_left K hNpos
    exact_mod_cast this
  -- the blocks
  obtain ⟨L0, hL, hcov, hpw⟩ := td_decomp_aux Aᵀ hS e rfl
  set L : List (Finset τ × Finset τ) := (∅, ∅) :: L0 with hLdef
  set n := L.length with hn
  have hn0 : 0 < n := by simp [n, L]
  let blk : Fin n → Finset τ × Finset τ := fun l => L.get l
  have hblk : ∀ l, (blk l).1.card ≤ 1 ∧ DualTDLe Aᵀ e (blk l).2 := by
    intro l
    have hm : blk l ∈ L := List.get_mem L l
    rcases List.mem_cons.1 hm with h | h
    · rw [h]; exact ⟨by simp, .empty _⟩
    · exact ⟨(hL _ h).1, (hL _ h).2.1⟩
  have hcovL : ∀ j ∈ S, ∃ l, j ∈ (blk l).1 ∪ (blk l).2 := by
    intro j hj
    obtain ⟨p, hp, hjp⟩ := hcov j hj
    obtain ⟨l, hl⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem _ hp : p ∈ L)
    exact ⟨l, by rw [show blk l = p from hl]; exact hjp⟩
  have hpwL : L.Pairwise (Sep Aᵀ) := by
    refine List.Pairwise.cons ?_ hpw
    intro q _ j hj
    simp at hj
  have hsepL : ∀ l l', l ≠ l' → Sep Aᵀ (blk l) (blk l') := by
    intro l l' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact List.pairwise_iff_get.1 hpwL l l' h
    · intro j hj j' hj' a
      exact (List.pairwise_iff_get.1 hpwL l' l h j' hj' j hj a).symm
  let l0 : Fin n := ⟨0, hn0⟩
  let bo : τ → Fin n := fun j =>
    if h : ∃ l, j ∈ (blk l).1 ∪ (blk l).2 then h.choose else l0
  have hbo : ∀ j ∈ S, j ∈ (blk (bo j)).1 ∪ (blk (bo j)).2 := by
    intro j hj
    have hex := hcovL j hj
    simp only [bo, dif_pos hex]
    exact hex.choose_spec
  have hcolS : ∀ i j, A i j ≠ 0 → j ∉ R → j ∈ S := by
    intro i j hA0 hjR
    by_contra hjS
    exact hA0 (hz i j hjR hjS)
  let gr : ρ → Fin n := fun i =>
    if h : ∃ j, j ∉ R ∧ A i j ≠ 0 then bo h.choose else l0
  have hkey : ∀ i j, A i j ≠ 0 → j ∉ R → bo j = gr i := by
    intro i j hA0 hjR
    have hex : ∃ j, j ∉ R ∧ A i j ≠ 0 := ⟨j, hjR, hA0⟩
    simp only [gr, dif_pos hex]
    obtain ⟨h1R, h1A⟩ := hex.choose_spec
    by_contra hne
    rcases hsepL _ _ hne j (hbo j (hcolS i j hA0 hjR)) _
      (hbo _ (hcolS i _ h1A h1R)) i with h | h
    · exact hA0 (by simpa using h)
    · exact h1A (by simpa using h)
  -- local computation of rows
  have hrow : ∀ i (z z' : τ → ℤ), (∀ j, j ∈ R ∨ bo j = gr i → z j = z' j) →
      (A *ᵥ z) i = (A *ᵥ z') i := by
    intro i z z' hzz
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hA0 : A i j = 0
    · simp [hA0]
    · by_cases hjR : j ∈ R
      · rw [hzz j (Or.inl hjR)]
      · rw [hzz j (Or.inr (hkey i j hA0 hjR))]
  let Ab : Fin n → Matrix ρ τ ℤ := fun l i j => if gr i = l then A i j else 0
  have hAb : ∀ l (z : τ → ℤ) i, (Ab l *ᵥ z) i = if gr i = l then (A *ᵥ z) i else 0 := by
    intro l z i
    by_cases h : gr i = l
    · simp [Ab, h, mulVec, dotProduct]
    · simp [Ab, h, mulVec, dotProduct]
  let yb : Fin n → τ → ℤ := fun l j => if j ∈ R ∨ bo j = l then y j else 0
  have hyb : ∀ l, Ab l *ᵥ yb l = 0 := by
    intro l
    funext i
    rw [hAb]
    split_ifs with h
    · rw [hrow i (yb l) y (fun j hj => by simp [yb, ← h, hj]), hy]
    · rfl
  -- decompose each block by the induction hypothesis
  have hdec : ∀ l, ∃ M : ℕ, ∃ σ : Fin M → τ → ℤ,
      (∀ a, σ a ≠ 0 ∧ Ab l *ᵥ σ a = 0 ∧ Conf (σ a) (yb l) ∧ ∀ j, |σ a j| ≤ (K : ℤ)) ∧
        ∑ a, σ a = yb l := by
    intro l
    refine decomp_of_piece (Ab l) K (fun w hw hw0 => ?_) (yb l) (hyb l)
    refine hK (Ab l) ?_ (R ∪ (blk l).1) (blk l).2 ?_ ?_ ?_ w hw hw0
    · intro i j
      simp only [Ab]
      split_ifs
      · exact hA i j
      · simp
    · refine (Finset.card_union_le _ _).trans ?_
      have := (hblk l).1
      omega
    · intro i j hj1 hj2
      simp only [Ab]
      split_ifs with h
      · by_contra hA0
        have hjR : j ∉ R := fun h' => hj1 (Finset.mem_union_left _ h')
        have h1 := hbo j (hcolS i j hA0 hjR)
        rw [hkey i j hA0 hjR, h] at h1
        rcases Finset.mem_union.1 h1 with h1 | h1
        · exact hj1 (Finset.mem_union_right _ h1)
        · exact hj2 h1
      · rfl
    · refine td_supp_mono Aᵀ (Ab l)ᵀ (fun j a h => ?_) (hblk l).2
      show (if gr a = l then A a j else 0) = 0
      simp only [transpose_apply] at h
      simp [h]
  choose M σ hσ hσsum using hdec
  -- gluing
  let lof : τ → Fin n := fun j => if j ∈ R then l0 else bo j
  have hlof : ∀ j, j ∈ R ∨ bo j = lof j := by
    intro j
    by_cases h : j ∈ R
    · exact Or.inl h
    · right; simp [lof, h]
  have glue : ∀ z : Fin n → τ → ℤ, (∀ l, Ab l *ᵥ z l = 0) →
      (∀ l l', ∀ j ∈ R, z l j = z l' j) → (∀ l, Conf (z l) (yb l)) →
      A *ᵥ (fun j => z (lof j) j) = 0 ∧ Conf (fun j => z (lof j) j) y := by
    intro z hz0 hzR hzc
    refine ⟨?_, fun j => ?_⟩
    · funext i
      have := congrFun (hz0 (gr i)) i
      rw [hAb, if_pos rfl] at this
      rw [hrow i _ (z (gr i)) ?_, this]
      · intro j hj
        by_cases hjR : j ∈ R
        · exact hzR _ _ j hjR
        · have : lof j = bo j := by simp [lof, hjR]
          rcases hj with hj | hj
          · exact absurd hj hjR
          · simp only [this, hj]
    · have := hzc (lof j) j
      have hy' : yb (lof j) j = y j := by simp [yb, hlof j]
      rw [hy'] at this
      exact this
  -- case A: some block piece vanishes on R
  by_cases hcase : ∃ l a, ∀ j ∈ R, σ l a j = 0
  · obtain ⟨l, a, ha⟩ := hcase
    let z : Fin n → τ → ℤ := fun l' => if l' = l then σ l a else 0
    obtain ⟨hG1, hG2⟩ := glue z (fun l' => by
        by_cases h : l' = l
        · subst h; simp [z, (hσ l' a).2.1]
        · simp [z, h])
      (fun l1 l2 j hj => by
        by_cases h1 : l1 = l <;> by_cases h2 : l2 = l <;> simp [z, h1, h2, ha j hj])
      (fun l' => by
        by_cases h : l' = l
        · subst h; simp only [z, if_true]; exact (hσ l' a).2.2.1
        · simp only [z, if_neg h]; exact conf_zero _)
    refine ⟨_, ?_, hG1, hG2, fun j => ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j, σ l a j ≠ 0 := by
        by_contra h; push Not at h; exact (hσ l a).1 (funext h)
      have hjR : j ∉ R := fun h => hj (ha j h)
      have hyb0 : yb l j ≠ 0 := by
        intro h0
        have := ((hσ l a).2.2.1 j).2
        rw [h0, abs_zero] at this
        exact hj (abs_nonpos_iff.1 this)
      have hbl : bo j = l := by
        by_contra hne
        exact hyb0 (by simp [yb, hjR, hne])
      intro hG
      have := congrFun hG j
      simp only [lof, hjR, if_false, hbl, z, if_true, Pi.zero_apply] at this
      exact hj this
    · simp only [z]
      split_ifs
      · exact ((hσ l a).2.2.2 j).trans hKN
      · simp only [Pi.zero_apply, abs_zero]; positivity
  push Not at hcase
  -- case B: every piece is nonzero on R
  obtain ⟨j1, hj1R, hj1⟩ : ∃ j ∈ R, y j ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra h; push Not at h; exact hy0 (funext h)
    have hybj : yb (lof j) j ≠ 0 := by simp [yb, hlof j, hj]
    have hM : 0 < M (lof j) := by
      by_contra h0
      have h0' : M (lof j) = 0 := by omega
      apply hybj
      rw [← hσsum (lof j), Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro a _
      exact absurd a.2 (by omega)
    obtain ⟨j', hj'R, hj'⟩ := hcase (lof j) ⟨0, hM⟩
    refine ⟨j', hj'R, fun h0 => hj' ?_⟩
    have := ((hσ (lof j) ⟨0, hM⟩).2.2.1 j').2
    have hy' : yb (lof j) j' = y j' := by simp [yb, hj'R]
    rw [hy', h0, abs_zero] at this
    exact abs_nonpos_iff.1 this
  set m := R.card with hm
  let eR : Fin m → τ := fun q => (R.equivFin.symm q).1
  have heR : ∀ q, eR q ∈ R := fun q => (R.equivFin.symm q).2
  let v' : Fin m → ℤ := fun q => y (eR q)
  set k := (∑ j ∈ R, |y j|).toNat with hk
  have hkZ : ((k : ℕ) : ℤ) = ∑ j ∈ R, |y j| :=
    Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hk0 : 0 < k := by
    have : 0 < ∑ j ∈ R, |y j| :=
      lt_of_lt_of_le (abs_pos.2 hj1) (Finset.single_le_sum (f := fun j => |y j|)
        (fun _ _ => abs_nonneg _) hj1R)
    omega
  obtain ⟨bs, hbs⟩ := hN25 m k v'
  have hMk : ∀ l, M l ≤ k * Nf m := by
    intro l
    have h1 : ((M l : ℕ) : ℤ) ≤ (k : ℤ) := by
      rw [hkZ]
      calc ((M l : ℕ) : ℤ) = ∑ _a : Fin (M l), (1 : ℤ) := by simp
        _ ≤ ∑ a, ∑ j ∈ R, |σ l a j| := by
          refine Finset.sum_le_sum fun a _ => ?_
          obtain ⟨j, hjR, hj⟩ := hcase l a
          exact le_trans (Int.one_le_abs hj) (Finset.single_le_sum
            (f := fun j => |σ l a j|) (fun _ _ => abs_nonneg _) hjR)
        _ = ∑ j ∈ R, ∑ a, |σ l a j| := Finset.sum_comm
        _ = ∑ j ∈ R, |y j| := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [conf_sum_abs (σ l) (yb l) (fun a => (hσ l a).2.2.1) (hσsum l) j]
          simp [yb, hj]
    have h2 : M l ≤ k := by exact_mod_cast h1
    exact h2.trans (Nat.le_mul_of_pos_right k (hNf m))
  have hv : ∀ l q, ∑ a, σ l a (eR q) = v' q := by
    intro l q
    rw [← Finset.sum_apply, hσsum l]
    simp [yb, v', heR q]
  have hsel := fun l (j0 : Fin k) => block_select K (Nf m) k m eR bs v' j0 hbs (M l) (σ l)
    (hMk l) (fun a j => (hσ l a).2.2.2 j) (hv l)
  -- choose the uniform part index
  have hsumbs := (hsel l0 ⟨0, hk0⟩).1
  set q1 : Fin m := R.equivFin ⟨j1, hj1R⟩ with hq1
  have heq1 : eR q1 = j1 := by simp [eR, q1]
  obtain ⟨js, -, hjs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun l => bs l q1) (by
      show ∑ l, bs l q1 ≠ 0
      rw [hsumbs q1]; simp only [v', heq1]; exact hj1)
  choose T hTcard hTsum using fun l => (hsel l js).2
  let z : Fin n → τ → ℤ := fun l => ∑ a ∈ T l, σ l a
  have hzR : ∀ l q, z l (eR q) = bs js q := by
    intro l q
    simp only [z, Finset.sum_apply]
    exact hTsum l q
  obtain ⟨hG1, hG2⟩ := glue z
    (fun l => by
      simp only [z]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun a _ => (hσ l a).2.1)
    (fun l l' j hj => by
      have : j = eR (R.equivFin ⟨j, hj⟩) := by simp [eR]
      rw [this, hzR, hzR])
    (fun l => conf_subsum (σ l) (yb l) (fun a => (hσ l a).2.2.1) (hσsum l) (T l))
  refine ⟨_, ?_, hG1, hG2, fun j => ?_⟩
  · intro hG
    have := congrFun hG j1
    simp only [lof, hj1R, if_true, Pi.zero_apply] at this
    rw [← heq1, hzR] at this
    exact hjs this
  · show |z (lof j) j| ≤ _
    simp only [z, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (K : ℤ) fun a _ => (hσ _ a).2.2.2 j).trans ?_
    rw [nsmul_eq_mul]
    have := hTcard (lof j)
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

theorem allP (Δ : ℕ) : ∀ e r, ∃ U, PieceP Δ e r U
  | 0 => fun r => ⟨_, base Δ r⟩
  | e + 1 => step Δ e (allP Δ e)

end IDPDilation.KRAux

open IDPDilation IDPDilation.KRAux in
theorem solution (d Δ : ℕ) : ∃ U : ℕ, ∀ {ρ τ : Type} [Fintype ρ] [Fintype τ]
    [DecidableEq ρ] [DecidableEq τ] (A : Matrix ρ τ ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
    DualTDLe A.transpose d Finset.univ → ∀ y : τ → ℤ, A *ᵥ y = 0 →
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧
        gs.sum = y := by
  obtain ⟨U, hU⟩ := allP Δ d 0
  refine ⟨U, ?_⟩
  intro ρ τ _ _ _ _ A hA hd y hy
  obtain ⟨M, σ, hσ, hsum⟩ := decomp_of_piece A U
    (fun w hw hw0 => hU A hA ∅ Finset.univ (by simp) (by simp) hd w hw hw0) y hy
  refine ⟨List.ofFn σ, ?_, by rw [List.sum_ofFn, hsum]⟩
  intro g hg
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hg
  exact ⟨(hσ a).2.1, (hσ a).2.2.1, (hσ a).2.2.2⟩
