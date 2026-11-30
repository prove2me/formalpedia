-- Prove2me | solution 1 for RSGPaper.thm_5_3_chart_kernel_bounds
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T02:07:46.574633+00:00
-- url     : https://prove2.me/submissions/f02e3a9d-b651-4b84-ba29-8c7599736490

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.ZMod

open RSGRecognition Module

set_option autoImplicit false

namespace RSGPaper.Thm53K

open RSGPaper

/-! ### Characteristic two -/

lemma zz : ∀ z : ZMod 2, z + z = 0 := by decide

lemma pos_two {d : ℕ} (a : Pos d) : a + a = 0 := funext fun i => zz (a i)

lemma lab_two {r : ℕ} (a : Lab r) : a + a = 0 := funext fun i => zz (a i)

lemma prof_two {d r : ℕ} (f : Profile d r) : f + f = 0 := funext fun x => lab_two (f x)

lemma pinv_l {V : Type} (ρ : Equiv.Perm V) (x : V) : ρ⁻¹ (ρ x) = x := ρ.symm_apply_apply x

lemma pinv_r {V : Type} (ρ : Equiv.Perm V) (x : V) : ρ (ρ⁻¹ x) = x := ρ.apply_symm_apply x

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-! ### Derivatives of profiles -/

section Prof

variable {d r : ℕ}

lemma delta_apply (a : Pos d) (f : Profile d r) (x : Pos d) :
    delta a f x = f x + f (x + a) := rfl

/-- Translation `T_a f (x) = f (x + a)`. -/
def tr (a : Pos d) : Profile d r →ₗ[ZMod 2] Profile d r :=
  LinearMap.funLeft (ZMod 2) (Lab r) (fun x => x + a)

lemma tr_apply (a : Pos d) (f : Profile d r) (x : Pos d) : tr a f x = f (x + a) := rfl

lemma delta_eq (a : Pos d) (f : Profile d r) : delta a f = f + tr a f := rfl

lemma delta_delta (b : Pos d) (g : Profile d r) : delta b (delta b g) = 0 := by
  funext x
  simp only [delta_apply, Pi.zero_apply]
  rw [add_assoc x b b, pos_two, add_zero]
  calc g x + g (x + b) + (g (x + b) + g x) = (g x + g x) + (g (x + b) + g (x + b)) := by abel
    _ = 0 := by rw [lab_two, lab_two, add_zero]

lemma delta_zero_dir (g : Profile d r) : delta (0 : Pos d) g = 0 := by
  funext x
  simp only [delta_apply, add_zero, Pi.zero_apply, lab_two]

lemma delta_add_dir (y₁ y₂ : Pos d) (g : Profile d r) :
    delta (y₁ + y₂) g = delta y₁ g + delta y₂ g + delta y₁ (delta y₂ g) := by
  funext x
  simp only [delta_apply, Pi.add_apply]
  have e1 : x + y₁ + y₂ = x + (y₁ + y₂) := by abel
  rw [e1]
  have h := lab_two (g x)
  have h1 := lab_two (g (x + y₁))
  have h2 := lab_two (g (x + y₂))
  calc g x + g (x + (y₁ + y₂))
      = g x + g (x + (y₁ + y₂)) + (g x + g x) +
          (g (x + y₁) + g (x + y₁)) + (g (x + y₂) + g (x + y₂)) := by
        rw [h, h1, h2]; simp
    _ = _ := by abel

/-- The subset derivative `Δ_S g (x) = Σ_{U ⊆ S} g (x + Σ U)`. -/
def deltaS (S : Finset (Pos d)) (g : Profile d r) : Profile d r :=
  fun x => ∑ U ∈ S.powerset, g (x + ∑ u ∈ U, u)

lemma deltaS_empty (g : Profile d r) : deltaS ∅ g = g := by
  funext x
  simp [deltaS]

lemma deltaS_add (S : Finset (Pos d)) (g h : Profile d r) :
    deltaS S (g + h) = deltaS S g + deltaS S h := by
  funext x
  simp [deltaS, Finset.sum_add_distrib]

lemma deltaS_zero (S : Finset (Pos d)) : deltaS S (0 : Profile d r) = 0 := by
  funext x
  simp [deltaS]

lemma deltaS_smul (S : Finset (Pos d)) (c : ZMod 2) (g : Profile d r) :
    deltaS S (c • g) = c • deltaS S g := by
  funext x
  simp [deltaS, Finset.smul_sum]

/-- `Δ_S` as a linear map. -/
def deltaSL (S : Finset (Pos d)) : Profile d r →ₗ[ZMod 2] Profile d r where
  toFun := deltaS S
  map_add' := deltaS_add S
  map_smul' := deltaS_smul S

lemma deltaS_insert {b : Pos d} {S : Finset (Pos d)} (hb : b ∉ S) (g : Profile d r) :
    deltaS (insert b S) g = deltaS S (delta b g) := by
  funext x
  simp only [deltaS, delta_apply]
  rw [Finset.sum_powerset_insert hb, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  have hbU : b ∉ U := fun h => hb (Finset.mem_powerset.mp hU h)
  rw [Finset.sum_insert hbU]
  congr 1
  abel

lemma deltaS_insert' {b : Pos d} {S : Finset (Pos d)} (hb : b ∉ S) (g : Profile d r) :
    deltaS (insert b S) g = delta b (deltaS S g) := by
  funext x
  simp only [deltaS, delta_apply]
  rw [Finset.sum_powerset_insert hb]
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  have hbU : b ∉ U := fun h => hb (Finset.mem_powerset.mp hU h)
  rw [Finset.sum_insert hbU]
  congr 1
  abel

lemma delta_deltaS_mem {b : Pos d} {S : Finset (Pos d)} (hb : b ∈ S) (g : Profile d r) :
    delta b (deltaS S g) = 0 := by
  have hS : S = insert b (S.erase b) := (Finset.insert_erase hb).symm
  rw [hS, deltaS_insert' (Finset.notMem_erase b S), delta_delta]

lemma deltaS_delta_mem {b : Pos d} {S : Finset (Pos d)} (hb : b ∈ S) (g : Profile d r) :
    deltaS S (delta b g) = 0 := by
  have hS : S = insert b (S.erase b) := (Finset.insert_erase hb).symm
  rw [hS, deltaS_insert (Finset.notMem_erase b S), delta_delta, deltaS_zero]

lemma deltaS_deltaS : ∀ (S U : Finset (Pos d)) (g : Profile d r),
    deltaS S (deltaS U g) = if Disjoint S U then deltaS (S ∪ U) g else 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro U g; simp [deltaS_empty]
  | @insert b S hbS ih =>
    intro U g
    rw [deltaS_insert hbS]
    by_cases hbU : b ∈ U
    · rw [delta_deltaS_mem hbU, deltaS_zero, if_neg]
      rw [Finset.disjoint_insert_left]
      exact fun h => h.1 hbU
    · rw [← deltaS_insert' hbU, ih]
      have hd : Disjoint S (insert b U) ↔ Disjoint (insert b S) U := by
        rw [Finset.disjoint_insert_right, Finset.disjoint_insert_left]
        exact ⟨fun h => ⟨hbU, h.2⟩, fun h => ⟨hbS, h.2⟩⟩
      have hu : S ∪ insert b U = insert b S ∪ U := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      by_cases h : Disjoint (insert b S) U
      · rw [if_pos (hd.mpr h), if_pos h, hu]
      · rw [if_neg (fun h' => h (hd.mp h')), if_neg h]

/-! ### The filtration argument for the degree bound -/

/-- `g` is killed by every `Δ_S` with `S ⊆ B` and `m + |S| > k`. -/
def Zset (B : Finset (Pos d)) (k m : ℕ) (g : Profile d r) : Prop :=
  ∀ S ⊆ B, k + 1 ≤ m + S.card → deltaS S g = 0

lemma Zset_mono {B : Finset (Pos d)} {k m : ℕ} {g : Profile d r} (h : Zset B k (m + 1) g) :
    Zset B k m g := fun S hS hk => h S hS (by omega)

lemma Zset_add {B : Finset (Pos d)} {k m : ℕ} {g h : Profile d r} (hg : Zset B k m g)
    (hh : Zset B k m h) : Zset B k m (g + h) := fun S hS hk => by
  rw [deltaS_add, hg S hS hk, hh S hS hk, add_zero]

lemma Zset_step {B : Finset (Pos d)} (hB : Submodule.span (ZMod 2) (B : Set (Pos d)) = ⊤)
    (k : ℕ) (y : Pos d) : ∀ (m : ℕ) (g : Profile d r), Zset B k m g → Zset B k (m + 1) (delta y g) := by
  classical
  have hy : y ∈ Submodule.span (ZMod 2) (B : Set (Pos d)) := by rw [hB]; trivial
  induction hy using Submodule.span_induction with
  | mem b hb =>
    intro m g hg S hS hk
    by_cases hbS : b ∈ S
    · exact deltaS_delta_mem hbS g
    · rw [← deltaS_insert hbS]
      refine hg _ (Finset.insert_subset hb hS) ?_
      rw [Finset.card_insert_of_notMem hbS]
      omega
  | zero =>
    intro m g _ S _ _
    rw [delta_zero_dir, deltaS_zero]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    intro m g hg
    rw [delta_add_dir]
    exact Zset_add (Zset_add (ih₁ m g hg) (ih₂ m g hg)) (ih₁ m _ (Zset_mono (ih₂ m g hg)))
  | smul c y _ ih =>
    intro m g hg
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul, delta_zero_dir]
      intro S _ _
      exact deltaS_zero S
    · rw [one_smul]
      exact ih m g hg

lemma Zset_fold {B : Finset (Pos d)} (hB : Submodule.span (ZMod 2) (B : Set (Pos d)) = ⊤)
    (k : ℕ) (g : Profile d r) (hg : Zset B k 0 g) :
    ∀ l : List (Pos d), Zset B k l.length (l.foldr (fun b g => delta b g) g) := by
  intro l
  induction l with
  | nil => simpa using hg
  | cons b l ih =>
    simp only [List.foldr_cons, List.length_cons]
    exact Zset_step hB k b _ _ ih

/-! ### Linear-algebra helpers -/

/-- Rank–nullity for a map restricted to a subspace. -/
lemma rank_nullity {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (S : Submodule (ZMod 2) (Profile d r)) (f : Profile d r →ₗ[ZMod 2] W) :
    finrank (ZMod 2) (S.map f) + finrank (ZMod 2) ↥(S ⊓ LinearMap.ker f) =
      finrank (ZMod 2) S := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker f).comap S.subtype = (S ⊓ LinearMap.ker f).comap S.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h
  exact h

lemma finrank_lab : finrank (ZMod 2) (Lab r) = r := by
  simp [Module.finrank_fintype_fun_eq_card]

/-! ### The degree bound from rank bounds -/

lemma deltaS_mem_of_inv (D : Submodule (ZMod 2) (Profile d r)) (B : Finset (Pos d))
    (hinv : ∀ b ∈ B, ∀ f ∈ D, tr b f ∈ D) :
    ∀ U ⊆ B, ∀ f ∈ D, deltaS U f ∈ D := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => intro _ f hf; rw [deltaS_empty]; exact hf
  | @insert b U hbU ih =>
    intro hsub f hf
    rw [deltaS_insert' hbU]
    have hU := ih ((Finset.subset_insert b U).trans hsub) f hf
    rw [delta_eq]
    exact D.add_mem hU (hinv b (hsub (Finset.mem_insert_self b U)) _ hU)

lemma degree_bound (D : Submodule (ZMod 2) (Profile d r)) (B : Finset (Pos d))
    (hB : Submodule.span (ZMod 2) (B : Set (Pos d)) = ⊤)
    (hinv : ∀ b ∈ B, ∀ f ∈ D, tr b f ∈ D)
    (hrank : ∀ b ∈ B, finrank (ZMod 2) (D.map (delta b)) ≤ r) (hr : 0 < r) :
    ∀ f ∈ D, BoolDegreeLE f (1 + Nat.log 2 r) := by
  classical
  intro f hf
  by_cases hf0 : f = 0
  · intro a
    have hz : Zset B 0 0 f := fun S _ _ => by rw [hf0, deltaS_zero]
    have := Zset_fold hB 0 f hz (List.ofFn a)
    have h := this ∅ (Finset.empty_subset _) (by simp)
    rwa [deltaS_empty] at h
  -- a maximal set of basis directions with nonzero derivative
  let P := B.powerset.filter (fun J => deltaS J f ≠ 0)
  have hP : P.Nonempty := ⟨∅, by simp [P, deltaS_empty, hf0]⟩
  obtain ⟨J, hJP, hJmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hJP
  obtain ⟨hJB, hJf⟩ := hJP
  set k := J.card with hk
  have hZ : Zset B k 0 f := by
    intro S hS hcard
    by_contra hne
    have := hJmax S (by simp [P, hS, hne])
    omega
  have hkle : k ≤ 1 + Nat.log 2 r := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · omega
    obtain ⟨j, hj⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
    set J' := J.erase j
    have hjJ' : j ∉ J' := Finset.notMem_erase j J
    have hJeq : insert j J' = J := Finset.insert_erase hj
    let x : J'.powerset → Profile d r := fun U => deltaS U.1 (delta j f)
    have hxmem : ∀ U, x U ∈ D.map (delta j) := by
      intro U
      have hU : U.1 ⊆ J' := Finset.mem_powerset.mp U.2
      have hjU : j ∉ U.1 := fun h => hjJ' (hU h)
      refine ⟨deltaS U.1 f, deltaS_mem_of_inv D B hinv U.1
        (hU.trans ((Finset.erase_subset j J).trans hJB)) f hf, ?_⟩
      show delta j (deltaS U.1 f) = deltaS U.1 (delta j f)
      rw [← deltaS_insert' hjU, deltaS_insert hjU]
    have hli : LinearIndependent (ZMod 2) x := by
      rw [linearIndependent_iff']
      intro s c hsum
      by_contra hne
      push Not at hne
      obtain ⟨i₀, hi₀s, hci₀⟩ := hne
      let s' := s.filter (fun i => c i ≠ 0)
      have hs' : s'.Nonempty := ⟨i₀, by simp [s', hi₀s, hci₀]⟩
      obtain ⟨U₀, hU₀s', hU₀min⟩ := Finset.exists_min_image s' (fun i => i.1.card) hs'
      simp only [s', Finset.mem_filter] at hU₀s'
      have happ := congrArg (deltaSL (r := r) (J' \ U₀.1)) hsum
      rw [map_sum, map_zero] at happ
      rw [Finset.sum_eq_single U₀] at happ
      · rw [map_smul] at happ
        change c U₀ • deltaS (J' \ U₀.1) (deltaS U₀.1 (delta j f)) = 0 at happ
        rw [deltaS_deltaS, if_pos Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.mem_powerset.mp U₀.2)] at happ
        have hc1 : c U₀ = 1 := (zmod2_cases (c U₀)).resolve_left hU₀s'.2
        rw [hc1, one_smul, ← deltaS_insert hjJ', hJeq] at happ
        exact hJf happ
      · intro i his hne
        rw [map_smul]
        by_cases hci : c i = 0
        · rw [hci, zero_smul]
        change c i • deltaS (J' \ U₀.1) (deltaS i.1 (delta j f)) = 0
        rw [deltaS_deltaS]
        split_ifs with hdis
        · exfalso
          have hsub : i.1 ⊆ U₀.1 := by
            intro z hz
            by_contra hzU
            exact Finset.disjoint_left.mp hdis
              (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp i.2 hz, hzU⟩) hz
          have hne' : i.1 ≠ U₀.1 := fun h => hne (Subtype.ext h)
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
          have := hU₀min i (by simp [s', his, hci])
          omega
        · rw [smul_zero]
      · intro h; exact absurd hU₀s'.1 h
    let x' : J'.powerset → D.map (delta j) := fun U => ⟨x U, hxmem U⟩
    have hli' : LinearIndependent (ZMod 2) x' :=
      LinearIndependent.of_comp (D.map (delta j)).subtype hli
    have hcard := hli'.fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_powerset, Finset.card_erase_of_mem hj] at hcard
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      (hcard.trans (hrank j (hJB hj)))
    omega
  intro a
  have := Zset_fold hB k f hZ (List.ofFn a)
  have h := this ∅ (Finset.empty_subset _) (by simp; omega)
  rwa [deltaS_empty] at h

/-! ### The dimension bound -/

/-- Profiles in `D` killed by `Δ_b` for every `b ∈ S`. -/
def Dker (D : Submodule (ZMod 2) (Profile d r)) (S : Finset (Pos d)) :
    Submodule (ZMod 2) (Profile d r) where
  carrier := {f | f ∈ D ∧ ∀ b ∈ S, delta b f = 0}
  add_mem' := fun {f g} hf hg => ⟨D.add_mem hf.1 hg.1, fun b hb => by
    rw [map_add, hf.2 b hb, hg.2 b hb, add_zero]⟩
  zero_mem' := ⟨D.zero_mem, fun b _ => map_zero _⟩
  smul_mem' := fun c f hf => ⟨D.smul_mem c hf.1, fun b hb => by rw [map_smul, hf.2 b hb, smul_zero]⟩

lemma dim_bound (D : Submodule (ZMod 2) (Profile d r)) (B : Finset (Pos d))
    (hB : Submodule.span (ZMod 2) (B : Set (Pos d)) = ⊤)
    (hrank : ∀ b ∈ B, finrank (ZMod 2) (D.map (delta b)) ≤ r) :
    finrank (ZMod 2) D ≤ B.card * r + r := by
  classical
  -- removing one derivative at a time
  have step : ∀ S ⊆ B, finrank (ZMod 2) D ≤ finrank (ZMod 2) (Dker D S) + S.card * r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have : Dker D ∅ = D := by ext f; simp [Dker]
      rw [this]; simp
    | @insert b S hbS ih =>
      intro hsub
      have h1 := ih ((Finset.subset_insert b S).trans hsub)
      have hrn := rank_nullity (Dker D S) (delta b)
      have hle : (Dker D S).map (delta b) ≤ D.map (delta b) :=
        Submodule.map_mono (fun f hf => hf.1)
      have hm := (Submodule.finrank_mono hle).trans (hrank b (hsub (Finset.mem_insert_self b S)))
      have heq : Dker D S ⊓ LinearMap.ker (delta b) = Dker D (insert b S) := by
        ext f
        simp only [Submodule.mem_inf, LinearMap.mem_ker, Dker, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hD, hS⟩, hb⟩
          exact ⟨hD, fun c hc => hc.elim (fun h => h ▸ hb) (hS c)⟩
        · rintro ⟨hD, hS⟩
          exact ⟨⟨hD, fun c hc => hS c (Or.inr hc)⟩, hS b (Or.inl rfl)⟩
      rw [heq] at hrn
      rw [Finset.card_insert_of_notMem hbS]
      nlinarith
  have hB' := step B le_rfl
  -- a profile killed by all basis derivatives is constant
  have hconst : ∀ f ∈ Dker D B, ∀ x, f x = f 0 := by
    intro f hf
    let Inv : Submodule (ZMod 2) (Pos d) :=
      { carrier := {y | ∀ x, f (x + y) = f x}
        add_mem' := fun {y₁ y₂} h₁ h₂ x => by rw [← add_assoc, h₂, h₁]
        zero_mem' := fun x => by rw [add_zero]
        smul_mem' := fun c y hy x => by
          rcases zmod2_cases c with rfl | rfl
          · rw [zero_smul, add_zero]
          · rw [one_smul]; exact hy x }
    have hBInv : (B : Set (Pos d)) ⊆ Inv := by
      intro b hb x
      have h := congrFun (hf.2 b hb) x
      simp only [delta_apply, Pi.zero_apply] at h
      have := congrArg (· + f x) h
      simp only [zero_add] at this
      rw [← this, add_comm (f x), add_assoc, lab_two, add_zero]
    have hInv : Inv = ⊤ := by
      rw [eq_top_iff, ← hB]
      exact Submodule.span_le.mpr hBInv
    intro x
    have hx : x ∈ Inv := by rw [hInv]; trivial
    have := hx 0
    rwa [zero_add] at this
  have hlast : finrank (ZMod 2) (Dker D B) ≤ r := by
    have hrn := rank_nullity (Dker D B) (LinearMap.proj (R := ZMod 2) (φ := fun _ : Pos d => Lab r) 0)
    have hbot : Dker D B ⊓ LinearMap.ker (LinearMap.proj (R := ZMod 2)
        (φ := fun _ : Pos d => Lab r) 0) = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_inf, LinearMap.mem_ker] at hf
      rw [Submodule.mem_bot]
      funext x
      rw [hconst f hf.1 x]
      exact hf.2
    rw [hbot, finrank_bot] at hrn
    have := Submodule.finrank_le ((Dker D B).map (LinearMap.proj (R := ZMod 2)
      (φ := fun _ : Pos d => Lab r) 0))
    rw [finrank_lab] at this
    omega
  omega

end Prof

/-! ### The chart part -/

section Chart

variable {V : Type} [Finite V] {G : SimpleGraph V} {ch : BinaryChart V}

/-- `h` is the pure label translation by `f` in the chart. -/
def IsPure (ch : BinaryChart V) (h : Equiv.Perm V) (f : Profile ch.d ch.r) : Prop :=
  ∀ p : Pos ch.d × Lab ch.r, ch.coord (h (ch.coord.symm p)) = (p.1, p.2 + f p.1)

/-- The set of profiles of pure translations in `H` is a subspace. -/
def kerSub (ch : BinaryChart V) (H : Subgroup (Equiv.Perm V)) :
    Submodule (ZMod 2) (Profile ch.d ch.r) where
  carrier := {f | ∃ h ∈ H, IsPure ch h f}
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, hh₁, e₁⟩ ⟨h₂, hh₂, e₂⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, fun p => ?_⟩
    show ch.coord (h₁ (h₂ (ch.coord.symm p))) = _
    rw [← ch.coord.symm_apply_apply (h₂ (ch.coord.symm p)), e₂, e₁]
    simp only [Pi.add_apply, Prod.mk.injEq, true_and]
    abel
  zero_mem' := ⟨1, H.one_mem, fun p => by simp⟩
  smul_mem' := by
    rintro c f ⟨h, hh, e⟩
    rcases zmod2_cases c with rfl | rfl
    · exact ⟨1, H.one_mem, fun p => by simp⟩
    · exact ⟨h, hh, by simpa using e⟩

lemma positionKernel_eq (H : Subgroup (Equiv.Perm V)) :
    positionKernel ch H = kerSub ch H :=
  Submodule.span_eq (kerSub ch H)

lemma isPure_unique {h : Equiv.Perm V} {f₁ f₂ : Profile ch.d ch.r} (h₁ : IsPure ch h f₁)
    (h₂ : IsPure ch h f₂) : f₁ = f₂ := by
  funext y
  have := (h₁ (y, 0)).symm.trans (h₂ (y, 0))
  simpa using this

variable (hconn : G.Connected) {H : Subgroup (Equiv.Perm V)} (hH : H ≤ GraphAut G)
  (hchart : ∀ h ∈ H, InChart ch h) {σ : IdxType G IndexKind.edge → GraphAut G}
  (hσ : IsSystem G IndexKind.edge σ) (hsupp : Supports G IndexKind.edge H σ)

include hchart hσ hsupp in
/-- The reverser of an edge in direction `a` lies in `H` with chart shift `a`. -/
lemma reverser {u v : V} (huv : G.Adj u v) {a : Pos ch.d}
    (hdir : (ch.coord v).1 = (ch.coord u).1 + a) :
    ∃ ρ ∈ H, ∃ g : Profile ch.d ch.r, ∀ p, ch.coord (ρ (ch.coord.symm p)) = (p.1 + a, p.2 + g p.1) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hρ := hsupp.1 e
  obtain ⟨b, g, hbg⟩ := hchart _ hρ
  have hval : ValidAt G (.inr e) (σ e) := hσ.1 e
  have hu : (σ e).val u = v := (hval.2.2 u v rfl).1
  have hb := hbg (ch.coord u)
  rw [ch.coord.symm_apply_apply, hu] at hb
  have hab : b = a := by
    have h1 := congrArg Prod.fst hb
    simp only at h1
    rw [hdir] at h1
    exact (add_left_cancel h1).symm
  exact ⟨(σ e).val, hρ, g, hab ▸ hbg⟩

include hchart in
lemma conj_pure {ρ : Equiv.Perm V} {a : Pos ch.d} {g : Profile ch.d ch.r}
    (hρg : ∀ p, ch.coord (ρ (ch.coord.symm p)) = (p.1 + a, p.2 + g p.1))
    {h : Equiv.Perm V} {f : Profile ch.d ch.r} (hf : IsPure ch h f) :
    IsPure ch (ρ * h * ρ⁻¹) (tr a f) := by
  intro p
  set q := ch.coord (ρ⁻¹ (ch.coord.symm p)) with hq
  have hpq : ch.coord.symm p = ρ (ch.coord.symm q) := by
    rw [hq, ch.coord.symm_apply_apply, pinv_r]
  have hp : p = (q.1 + a, q.2 + g q.1) := by
    rw [← hρg q, ← hpq, ch.coord.apply_symm_apply]
  show ch.coord (ρ (h (ρ⁻¹ (ch.coord.symm p)))) = _
  rw [hpq, pinv_l, ← ch.coord.symm_apply_apply (h (ch.coord.symm q)), hf q,
    hρg, hp]
  simp only [tr_apply, Prod.mk.injEq, true_and]
  rw [add_assoc q.1 a a, pos_two, add_zero]
  abel

include hchart hσ hsupp in
/-- Translation by an edge direction preserves the position kernel. -/
lemma tr_mem {u v : V} (huv : G.Adj u v) {a : Pos ch.d}
    (hdir : (ch.coord v).1 = (ch.coord u).1 + a) :
    ∀ f ∈ kerSub ch H, tr a f ∈ kerSub ch H := by
  obtain ⟨ρ, hρ, g, hρg⟩ := reverser hchart hσ hsupp huv hdir
  rintro f ⟨h, hh, hf⟩
  exact ⟨ρ * h * ρ⁻¹, H.mul_mem (H.mul_mem hρ hh) (H.inv_mem hρ), conj_pure hchart hρg hf⟩

include hH hchart hσ hsupp in
/-- The reverser centralizes the profiles vanishing at both endpoint positions. -/
lemma tr_fix {u v : V} (huv : G.Adj u v) {a : Pos ch.d}
    (hdir : (ch.coord v).1 = (ch.coord u).1 + a) :
    ∀ f ∈ kerSub ch H, f (ch.coord u).1 = 0 → f (ch.coord v).1 = 0 → tr a f = f := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hρ := hsupp.1 e
  obtain ⟨b, g, hbg⟩ := hchart _ hρ
  have hval : ValidAt G (.inr e) (σ e) := hσ.1 e
  have hu : (σ e).val u = v := (hval.2.2 u v rfl).1
  have hb := hbg (ch.coord u)
  rw [ch.coord.symm_apply_apply, hu] at hb
  have hab : b = a := by
    have h1 := congrArg Prod.fst hb
    simp only at h1
    rw [hdir] at h1
    exact (add_left_cancel h1).symm
  subst hab
  rintro f ⟨h, hh, hf⟩ hfu hfv
  have hfix : ∀ w, f (ch.coord w).1 = 0 → h w = w := by
    intro w hw
    have := hf (ch.coord w)
    rw [ch.coord.symm_apply_apply, hw, add_zero] at this
    exact ch.coord.injective this
  let h' : GraphAut G := ⟨h, hH hh⟩
  have he : edgeImage G h' e = e := by
    apply Subtype.ext
    change Sym2.map h s(u, v) = s(u, v)
    rw [Sym2.map_mk, hfix u hfu, hfix v hfv]
  have heq := hsupp.2 h' hh e
  change σ (edgeImage G h' e) = h' * σ e * h'⁻¹ at heq
  rw [he] at heq
  have hcomm : (σ e).val * h * (σ e).val⁻¹ = h := by
    have := congrArg Subtype.val heq
    change (σ e).val = h * (σ e).val * h⁻¹ at this
    calc (σ e).val * h * (σ e).val⁻¹ = h * (σ e).val * h⁻¹ * h * (σ e).val⁻¹ := by
          rw [← this]
      _ = h := by group
  have hp := conj_pure hchart hbg hf
  rw [hcomm] at hp
  exact isPure_unique hp hf

include hH hchart hσ hsupp in
lemma rank_le {u v : V} (huv : G.Adj u v) {a : Pos ch.d}
    (hdir : (ch.coord v).1 = (ch.coord u).1 + a) :
    finrank (ZMod 2) ((kerSub ch H).map (delta a)) ≤ ch.r := by
  set D := kerSub ch H
  set x := (ch.coord u).1
  have hv : (ch.coord v).1 = x + a := hdir
  let ev : Pos ch.d → (Profile ch.d ch.r →ₗ[ZMod 2] Lab ch.r) := fun y =>
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Pos ch.d => Lab ch.r) y
  set Dx := D ⊓ LinearMap.ker (ev x)
  set Dxa := D ⊓ LinearMap.ker (ev (x + a))
  have hT := tr_mem hchart hσ hsupp huv hdir
  have hF := tr_fix hH hchart hσ hsupp huv hdir
  -- (i) `Δ_a D_{x+a} ⊆ Δ_a D_x`
  have h1 : Dxa.map (delta a) ≤ Dx.map (delta a) := by
    rintro _ ⟨f, ⟨hfD, hfk⟩, rfl⟩
    refine ⟨tr a f, ⟨hT f hfD, ?_⟩, ?_⟩
    · show tr a f x = 0
      rw [tr_apply]; exact hfk
    · funext y
      simp only [delta_apply, tr_apply]
      rw [add_assoc y a a, pos_two, add_zero, add_comm]
  -- (ii) `Δ_a` kills `D_x ∩ D_{x+a}`
  have h2 : Dx ⊓ Dxa ≤ Dx ⊓ LinearMap.ker (delta a) := by
    rintro f ⟨⟨hfD, hfx⟩, ⟨-, hfxa⟩⟩
    refine ⟨⟨hfD, hfx⟩, ?_⟩
    show delta a f = 0
    rw [delta_eq, hF f hfD hfx (hv ▸ hfxa), prof_two]
  -- (iii) `Δ_a (D_x + D_{x+a}) = Δ_a D_x`
  set U := Dx ⊔ Dxa
  have hUmap : U.map (delta a) = Dx.map (delta a) := by
    rw [Submodule.map_sup]
    exact sup_eq_left.mpr h1
  have hUD : U ≤ D := sup_le inf_le_left inf_le_left
  -- rank–nullity bookkeeping
  have rD := rank_nullity D (delta a)
  have rU := rank_nullity U (delta a)
  have rX := rank_nullity Dx (delta a)
  have kUD : finrank (ZMod 2) ↥(U ⊓ LinearMap.ker (delta a)) ≤
      finrank (ZMod 2) ↥(D ⊓ LinearMap.ker (delta a)) :=
    Submodule.finrank_mono (inf_le_inf_right _ hUD)
  have kX : finrank (ZMod 2) ↥(Dx ⊓ Dxa) ≤ finrank (ZMod 2) ↥(Dx ⊓ LinearMap.ker (delta a)) :=
    Submodule.finrank_mono h2
  have sI := Submodule.finrank_sup_add_finrank_inf_eq Dx Dxa
  have rE : finrank (ZMod 2) (D.map (ev (x + a))) + finrank (ZMod 2) ↥Dxa = finrank (ZMod 2) D :=
    rank_nullity D (ev (x + a))
  have rX' : finrank (ZMod 2) (Dx.map (delta a)) + finrank (ZMod 2) ↥(Dx ⊓ LinearMap.ker (delta a)) =
      finrank (ZMod 2) ↥Dx := rX
  have rU' : finrank (ZMod 2) (Dx.map (delta a)) + finrank (ZMod 2) ↥(U ⊓ LinearMap.ker (delta a)) =
      finrank (ZMod 2) ↥U := by rw [← hUmap]; exact rU
  have sI' : finrank (ZMod 2) ↥U + finrank (ZMod 2) ↥(Dx ⊓ Dxa) =
      finrank (ZMod 2) ↥Dx + finrank (ZMod 2) ↥Dxa := sI
  have eLe : finrank (ZMod 2) (D.map (ev (x + a))) ≤ ch.r :=
    (Submodule.finrank_le _).trans_eq finrank_lab
  omega

include hconn hH hchart hσ hsupp in
lemma span_dir :
    Submodule.span (ZMod 2) {a : Pos ch.d | ∃ u v, G.Adj u v ∧ (ch.coord v).1 = (ch.coord u).1 + a}
      = ⊤ := by
  set Dir := {a : Pos ch.d | ∃ u v, G.Adj u v ∧ (ch.coord v).1 = (ch.coord u).1 + a}
  have key : ∀ {x y : V} (p : G.Walk x y),
      (ch.coord y).1 - (ch.coord x).1 ∈ Submodule.span (ZMod 2) Dir := by
    intro x y p
    induction p with
    | nil => rw [sub_self]; exact Submodule.zero_mem _
    | @cons x z y h q ih =>
      have hmem : (ch.coord z).1 - (ch.coord x).1 ∈ Dir := ⟨x, z, h, by abel⟩
      have : (ch.coord y).1 - (ch.coord x).1 =
          ((ch.coord y).1 - (ch.coord z).1) + ((ch.coord z).1 - (ch.coord x).1) := by abel
      rw [this]
      exact Submodule.add_mem _ ih (Submodule.subset_span hmem)
  obtain ⟨v₀⟩ := hconn.nonempty
  rw [eq_top_iff]
  intro y _
  obtain ⟨p₁⟩ := hconn.preconnected v₀ (ch.coord.symm (y, 0))
  obtain ⟨p₂⟩ := hconn.preconnected v₀ (ch.coord.symm (0, 0))
  have h1 := key p₁
  have h2 := key p₂
  rw [ch.coord.apply_symm_apply] at h1 h2
  have : y = (y - (ch.coord v₀).1) - (0 - (ch.coord v₀).1) := by abel
  rw [this]
  exact Submodule.sub_mem _ h1 h2

end Chart

end RSGPaper.Thm53K

open RSGPaper RSGPaper.Thm53K Module in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V)
    (ch : BinaryChart V) (hconn : G.Connected) (hcard : 2 ≤ Nat.card V)
    (H : Subgroup (Equiv.Perm V)) (hH : H ≤ GraphAut G) (hchart : ∀ h ∈ H, InChart ch h)
    (σ : IdxType G IndexKind.edge → GraphAut G) (hσ : IsSystem G IndexKind.edge σ)
    (hsupp : Supports G IndexKind.edge H σ) :
    (∀ a : Pos ch.d, a ≠ 0 →
      (∃ u v : V, G.Adj u v ∧ (ch.coord v).1 = (ch.coord u).1 + a) →
        Module.finrank (ZMod 2) ((positionKernel ch H).map (delta a)) ≤ ch.r) ∧
    Module.finrank (ZMod 2) (positionKernel ch H) ≤ (ch.d + 1) * ch.r ∧
    (0 < ch.r → ∀ f ∈ positionKernel ch H, BoolDegreeLE f (1 + Nat.log 2 ch.r)) := by
  classical
  rw [positionKernel_eq]
  set Dir := {a : Pos ch.d | ∃ u v, G.Adj u v ∧ (ch.coord v).1 = (ch.coord u).1 + a}
  have hspan := span_dir hconn hH hchart hσ hsupp
  obtain ⟨b, hbDir, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2) Dir
  let B : Finset (Pos ch.d) := (Set.toFinite b).toFinset
  have hBcoe : (B : Set (Pos ch.d)) = b := Set.Finite.coe_toFinset _
  have hB : Submodule.span (ZMod 2) (B : Set (Pos ch.d)) = ⊤ := by
    rw [hBcoe, hbspan, hspan]
  have hBDir : ∀ x ∈ B, x ∈ Dir := fun x hx => hbDir (by rw [← hBcoe]; exact hx)
  have hrank : ∀ x ∈ B, finrank (ZMod 2) ((kerSub ch H).map (delta x)) ≤ ch.r := by
    intro x hx
    obtain ⟨u, v, huv, hdir⟩ := hBDir x hx
    exact rank_le hH hchart hσ hsupp huv hdir
  have hinv : ∀ x ∈ B, ∀ f ∈ kerSub ch H, tr x f ∈ kerSub ch H := by
    intro x hx
    obtain ⟨u, v, huv, hdir⟩ := hBDir x hx
    exact tr_mem hchart hσ hsupp huv hdir
  refine ⟨?_, ?_, ?_⟩
  · rintro a - ⟨u, v, huv, hdir⟩
    exact rank_le hH hchart hσ hsupp huv hdir
  · have hd := dim_bound (kerSub ch H) B hB hrank
    have hli : LinearIndependent (ZMod 2) (fun x => x : B → Pos ch.d) := by
      have : (fun x => x : B → Pos ch.d) = ((↑) : b → Pos ch.d) ∘
          (Equiv.setCongr hBcoe) := by
        funext x; rfl
      rw [this]
      exact hbli.comp _ (Equiv.injective _)
    have hcardB := hli.finset_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcardB
    nlinarith
  · intro hr
    exact degree_bound (kerSub ch H) B hB hinv hrank hr
