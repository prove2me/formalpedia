-- Prove2me | Definitions.hex_bf.hex_f3.Def_HodgeComputerFormal_CechDeRham_PurityCech_AugCech
-- name    : HodgeComputerFormal_CechDeRham_PurityCech_AugCech
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:08:44.330977+00:00
-- url     : https://prove2.me/theorems/bff3325e-6325-50cc-9512-4d9ee41d9eb2
-- title:
--   HodgeComputer definitions: CechDeRham PurityCech AugCech
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityCech_AugCech` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityCech.lean

import Definitions.hex_86.hex_5a.Def_HodgeComputerFormal_CechDeRham_PurityCech_Core
import Definitions.hex_ac.hex_a4.Def_HodgeComputerFormal_CechDeRham_PermRegularAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u

section OrdTuplesExt

def embDrop {c q : ℕ} (β : Fin q ↪o Fin c) : Fin q ↪o Fin (c + 1) :=
  β.trans (finCastSuccEmb c)

@[simp]
lemma embDrop_apply {c q : ℕ} (β : Fin q ↪o Fin c) (j : Fin q) :
    embDrop β j = (β j).castSucc := rfl

lemma embDrop_injective {c q : ℕ} : Function.Injective (@embDrop c q) := fun β₁ β₂ h => by
  ext j
  have hj := congrArg (fun f : Fin q ↪o Fin (c + 1) => (f j).1) h
  exact hj

/-- Append `Fin.last c` to `γ : Fin r ↪o Fin c` to obtain `Fin (r + 1) ↪o Fin (c + 1)`. -/
def embSnoc {c r : ℕ} (γ : Fin r ↪o Fin c) : Fin (r + 1) ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono
    (Fin.snoc (fun j : Fin r => (γ j).castSucc) (Fin.last c))
    (by
      intro a b hab
      cases a using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last b))
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Fin.castSucc_lt_last (γ i)
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact Fin.castSucc_lt_castSucc_iff.mpr (γ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)))

@[simp]
lemma embSnoc_castSucc {c r : ℕ} (γ : Fin r ↪o Fin c) (j : Fin r) :
    embSnoc γ j.castSucc = (γ j).castSucc :=
  Fin.snoc_castSucc (α := fun _ => Fin (c + 1)) (p := fun i => (γ i).castSucc) (x := Fin.last c) (i := j)

@[simp]
lemma embSnoc_last {c r : ℕ} (γ : Fin r ↪o Fin c) :
    embSnoc γ (Fin.last r) = Fin.last c :=
  Fin.snoc_last (α := fun _ => Fin (c + 1)) (p := fun i => (γ i).castSucc) (x := Fin.last c)

lemma embSnoc_injective {c r : ℕ} : Function.Injective (@embSnoc c r) := fun γ₁ γ₂ h => by
  ext j
  have hj := congrArg (fun f : Fin (r + 1) ↪o Fin (c + 1) => (f j.castSucc).1) h
  simpa using hj

/-- Every `α : Fin (r + 1) ↪o Fin (c + 1)` either omits `Fin.last c` (is `embDrop β`) or hits it
at `Fin.last r` (is `embSnoc γ`). -/
lemma embDrop_or_embSnoc {c r : ℕ} (α : Fin (r + 1) ↪o Fin (c + 1)) :
    (∃ β : Fin (r + 1) ↪o Fin c, α = embDrop β) ∨ (∃ γ : Fin r ↪o Fin c, α = embSnoc γ) := by
  by_cases hlast : α (Fin.last r) = Fin.last c
  · right
    have hlt : ∀ j : Fin r, (α j.castSucc).1 < c := fun j => by
      have h1 : α j.castSucc < α (Fin.last r) := α.strictMono (Fin.castSucc_lt_last j)
      rw [hlast] at h1
      exact h1
    let γ : Fin r ↪o Fin c :=
      OrderEmbedding.ofStrictMono (fun j => ⟨(α j.castSucc).1, hlt j⟩) (fun a b hab => by
        show (α a.castSucc).1 < (α b.castSucc).1
        exact α.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab))
    refine ⟨γ, ?_⟩
    ext k
    cases k using Fin.lastCases with
    | last => simp [hlast]
    | cast j => simp only [embSnoc_castSucc]; rfl
  · left
    have hlt : ∀ k : Fin (r + 1), (α k).1 < c := fun k => by
      have hle : α k ≤ α (Fin.last r) := α.monotone (Fin.le_last k)
      have hne : (α (Fin.last r)).1 ≠ c := fun h => hlast (Fin.ext h)
      have hbd := (α (Fin.last r)).2
      have hle' : (α k).1 ≤ (α (Fin.last r)).1 := hle
      omega
    let β : Fin (r + 1) ↪o Fin c :=
      OrderEmbedding.ofStrictMono (fun k => ⟨(α k).1, hlt k⟩) (fun a b hab => by
        show (α a).1 < (α b).1
        exact α.strictMono hab)
    refine ⟨β, ?_⟩
    ext k; rfl

lemma embDrop_ne_embSnoc {c r : ℕ} (β : Fin (r + 1) ↪o Fin c) (γ : Fin r ↪o Fin c) :
    embDrop β ≠ embSnoc γ := fun h => by
  have h1 := congrArg (fun f : Fin (r + 1) ↪o Fin (c + 1) => f (Fin.last r)) h
  simp only [embDrop_apply, embSnoc_last] at h1
  exact Fin.castSucc_ne_last _ h1

lemma ordFace_embDrop {c q : ℕ} (k : Fin (q + 1)) (β : Fin (q + 1) ↪o Fin c) :
    ordFace k (embDrop β) = embDrop (ordFace k β) := by
  ext j; rfl

lemma ordFace_embSnoc_last {c r : ℕ} (γ : Fin r ↪o Fin c) :
    ordFace (Fin.last r) (embSnoc γ) = embDrop γ := by
  ext j
  simp [Fin.succAbove_last]

lemma ordFace_embSnoc_castSucc {c r : ℕ} (j : Fin (r + 1)) (γ : Fin (r + 1) ↪o Fin c) :
    ordFace j.castSucc (embSnoc γ) = embSnoc (ordFace j γ) := by
  ext k
  cases k using Fin.lastCases with
  | last =>
    simp only [ordFace_apply, embSnoc_last]
    have hlt : j.castSucc ≤ (Fin.last r).castSucc := Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
    rw [Fin.succAbove_of_le_castSucc _ _ hlt]
    change (embSnoc γ (Fin.last (r + 1))).1 = c
    rw [embSnoc_last]; rfl
  | cast m =>
    simp only [ordFace_apply, embSnoc_castSucc]
    rw [Fin.castSucc_succAbove_castSucc]
    simp

end OrdTuplesExt

section AlgAugCechDefs

variable {A : Type u} [CommRing A]

abbrev algAugCechObj {c : ℕ} (t : Fin c → A) (q : ℕ) : Type u :=
  (α : Fin q ↪o Fin c) → LocSub A t (ordFinset α)

private lemma locSubMap_ordFace_congr {c q : ℕ} (t : Fin c → A) (f : algAugCechObj t q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    locSubMap t h1 (f α) = locSubMap t h2 (f β) := by
  subst h; rfl

/-- Augmented alternating Čech differential `d_q : algAugCechObj t q →ₗ[A] algAugCechObj t (q + 1)`. -/
def algAugCechD {c : ℕ} (t : Fin c → A) (q : ℕ) :
    algAugCechObj t q →ₗ[A] algAugCechObj t (q + 1) where
  toFun f α :=
    ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α) (f (ordFace k α))
  map_add' f g := by
    funext α; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, locSubMap_algebraMap, ← Algebra.smul_def, smul_comm]

lemma algAugCechD_comp {c : ℕ} (t : Fin c → A) (q : ℕ) :
    (algAugCechD t (q + 1)).comp (algAugCechD t q) = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α)
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          locSubMap t (ordFinset_ordFace_subset j (ordFace k α)) (f (ordFace j (ordFace k α)))) = 0
  let T : Fin (q + 2) × Fin (q + 1) → LocSub A t (ordFinset α) := fun p =>
    (-1 : ℤ) ^ (p.1.1 + p.2.1) •
      locSubMap t ((ordFinset_ordFace_subset p.2 (ordFace p.1 α)).trans (ordFinset_ordFace_subset p.1 α))
        (f (ordFace p.2 (ordFace p.1 α)))
  have hrew : (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      locSubMap t (ordFinset_ordFace_subset k α)
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          locSubMap t (ordFinset_ordFace_subset j (ordFace k α)) (f (ordFace j (ordFace k α))))) =
      ∑ p : Fin (q + 2) × Fin (q + 1), T p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, zsmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T]
    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← AlgHom.comp_apply, locSubMap_comp]
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (q + 2) × Fin (q + 1) => p.2.castSucc < p.1)]
  have hneg : ∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) => p.2.castSucc < p.1), T p =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin (q + 2) × Fin (q + 1) => ¬ p.2.castSucc < p.1), T p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hp).2))))
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun p' hp' => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hlt : p.2.1 < p.1.1 := (Finset.mem_filter.mp hp).2
      change p.2.1 ≤ p.1.1 - 1; omega
    · have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have h2' : p₁.1 = p₂.1 := by
        apply Fin.ext
        have := congrArg Fin.val h2
        have hlt1 : p₁.2.1 < p₁.1.1 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.2.1 < p₂.1.1 := (Finset.mem_filter.mp hp₂).2
        simp only [Fin.val_pred] at this; omega
      exact Prod.ext h2' (Fin.castSucc_injective _ h1)
    · have hle : p'.1.1 ≤ p'.2.1 := not_lt.mp (Finset.mem_filter.mp hp').2
      have hne : p'.1 ≠ Fin.last (q + 1) := fun h => by
        have := congrArg Fin.val h; rw [Fin.val_last] at this; have := p'.2.2; omega
      refine ⟨(p'.2.succ, p'.1.castPred hne), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change p'.1.1 < p'.2.1 + 1; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      dsimp only [T]
      have hface := ordFace_ordFace_of_lt α p.1 p.2 hlt
      have hmap := locSubMap_ordFace_congr t f hface
        ((ordFinset_ordFace_subset p.2 (ordFace p.1 α)).trans (ordFinset_ordFace_subset p.1 α))
        ((ordFinset_ordFace_subset _ (ordFace p.2.castSucc α)).trans (ordFinset_ordFace_subset p.2.castSucc α))
      rw [hmap, ← neg_smul]
      congr 1
      have hlt' : p.2.1 < p.1.1 := hlt
      have hp1_ne : p.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hlt'; omega
      let m := p.2.1 + (p.1.1 - 1)
      have hm1 : p.1.1 + p.2.1 = m + 1 := by omega
      have hm2 : p.2.1 + (p.1.pred hp1_ne).1 = m := by simp [m]
      rw [hm1, Fin.val_castSucc, hm2, pow_succ, mul_neg_one]
  rw [hneg, neg_add_cancel]

/-- The augmented alternating Čech complex `algAugCech A t` as a `KComplex A`. -/
def algAugCech (A : Type u) [CommRing A] {c : ℕ} (t : Fin c → A) : KComplex.{u, u} A :=
  KComplex.ofNat (fun q => algAugCechObj t q) (fun q => algAugCechD t q) (fun q => algAugCechD_comp t q)

/-- Canonical `A`-algebra isomorphism `A ≃ₐ[A] LocSub A t ∅`. -/
def locEmptyEquiv {c : ℕ} (t : Fin c → A) : A ≃ₐ[A] LocSub A t ∅ := by
  refine AlgEquiv.ofBijective (Algebra.ofId A (LocSub A t ∅)) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (prodSub t ∅) hab
    have h1 : prodSub t ∅ = 1 := by rw [prodSub_eq, Finset.prod_empty]
    simpa [h1] using hm
  · intro z
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (prodSub t ∅) z
    have h1 : prodSub t ∅ = 1 := by rw [prodSub_eq, Finset.prod_empty]
    have h2 : algebraMap A (LocSub A t ∅) (prodSub t ∅) = 1 :=
      (congrArg (algebraMap A (LocSub A t ∅)) h1).trans (map_one _)
    rw [h2, one_pow, mul_one] at ha
    exact ⟨a, ha.symm⟩

/-- For `S ⊆ T`, `LocSub A t S` maps into `LocSub B (algebraMap A B ∘ t) S` along any `Algebra A B`. -/
def locSubBaseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (S : Finset (Fin c)) : LocSub A t S →ₐ[A] LocSub B (algebraMap A B ∘ t) S := by
  have hprod : prodSub (algebraMap A B ∘ t) S = algebraMap A B (prodSub t S) := by
    rw [prodSub_eq, prodSub_eq, map_prod]; rfl
  have hunit : IsUnit ((Algebra.ofId A (LocSub B (algebraMap A B ∘ t) S)) (prodSub t S)) := by
    change IsUnit (algebraMap A (LocSub B (algebraMap A B ∘ t) S) (prodSub t S))
    rw [IsScalarTower.algebraMap_apply A B, ← hprod]
    exact IsLocalization.Away.algebraMap_isUnit (prodSub (algebraMap A B ∘ t) S)
  exact IsLocalization.Away.liftAlgHom (prodSub t S) (f := Algebra.ofId A (LocSub B (algebraMap A B ∘ t) S)) hunit

@[simp]
lemma locSubBaseChange_algebraMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (S : Finset (Fin c)) (a : A) :
    locSubBaseChange t B S (algebraMap A (LocSub A t S) a) =
      algebraMap B (LocSub B (algebraMap A B ∘ t) S) (algebraMap A B a) := by
  dsimp only [locSubBaseChange]
  rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact IsScalarTower.algebraMap_apply A B _ a

lemma locSubBaseChange_comp_locSubMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    {S T : Finset (Fin c)} (hST : S ⊆ T) (x : LocSub A t S) :
    locSubBaseChange t B T (locSubMap t hST x) =
      locSubMap (algebraMap A B ∘ t) hST (locSubBaseChange t B S x) := by
  have hhom : ((locSubBaseChange t B T).toRingHom.comp (locSubMap t hST).toRingHom) =
      ((locSubMap (algebraMap A B ∘ t) hST).toRingHom.comp (locSubBaseChange t B S).toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t S))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      locSubMap_algebraMap, locSubBaseChange_algebraMap]
  exact congrArg (fun f : LocSub A t S →+* _ => f x) hhom

lemma locSubBaseChange_invT {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (i : Fin c) :
    locSubBaseChange t B Finset.univ (invT t i) = invT (algebraMap A B ∘ t) i := by
  have hu : IsUnit (algebraMap B (LocFull B (algebraMap A B ∘ t)) (algebraMap A B (t i))) :=
    IsLocalization.Away.isUnit_of_dvd (prodT (algebraMap A B ∘ t))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  apply hu.mul_left_cancel
  conv_lhs => rw [← locSubBaseChange_algebraMap t B Finset.univ (t i)]
  rw [← map_mul, algebraMap_mul_invT, map_one]
  exact (algebraMap_mul_invT (algebraMap A B ∘ t) i).symm

lemma locSubBaseChange_mkFrac {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (a : A) (α : Fin c → ℕ) :
    locSubBaseChange t B Finset.univ (mkFrac t a α) =
      mkFrac (algebraMap A B ∘ t) (algebraMap A B a) α := by
  unfold mkFrac
  rw [map_mul, locSubBaseChange_algebraMap, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, locSubBaseChange_invT]

/-- Induced `A`-linear map `localCohomMod A t →ₗ[A] localCohomMod B (algebraMap A B ∘ t)`. -/
def localCohomModMap {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B] :
    localCohomMod A t →ₗ[A] localCohomMod B (algebraMap A B ∘ t) :=
  Submodule.mapQ (localCohomSub A t) ((localCohomSub B (algebraMap A B ∘ t)).restrictScalars A)
    (locSubBaseChange t B Finset.univ).toLinearMap (by
      refine iSup_le fun i => ?_
      rintro _ ⟨y, rfl⟩
      change locSubBaseChange t B Finset.univ
          (locSubMap t (Finset.subset_univ (Finset.univ.erase i)) y) ∈
        localCohomSub B (algebraMap A B ∘ t)
      rw [locSubBaseChange_comp_locSubMap]
      exact le_iSup
        (fun j : Fin c =>
          LinearMap.range (locSubMap (algebraMap A B ∘ t) (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
        i ⟨locSubBaseChange t B (Finset.univ.erase i) y, rfl⟩)

lemma localCohomModMap_mkMod {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (a : A) (α : Fin c → ℕ) :
    localCohomModMap t B (mkMod t a α) = mkMod (algebraMap A B ∘ t) (algebraMap A B a) α := by
  change Submodule.Quotient.mk (locSubBaseChange t B Finset.univ (mkFrac t a α)) = _
  rw [locSubBaseChange_mkFrac]; rfl

/-- Pullback of membership in `powIdeal` along `A → Localization.Away x`. -/
private lemma exists_pow_mul_mem_powIdeal_of_away {c : ℕ} (t : Fin c → A)
    (x : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away x B]
    (S : Finset (Fin c)) (n : Fin c → ℕ) (a : A)
    (ha : algebraMap A B a ∈ powIdeal (algebraMap A B ∘ t) S n) :
    ∃ k : ℕ, x ^ k * a ∈ powIdeal t S n := by
  classical
  have hmem : algebraMap A B a ∈
      Ideal.span (Finset.image (fun j => algebraMap A B (t j ^ n j)) S : Set B) := by
    have hset : ((fun j => (algebraMap A B ∘ t) j ^ n j) '' (S : Set (Fin c))) =
        (Finset.image (fun j => algebraMap A B (t j ^ n j)) S : Set B) := by
      ext y; simp [map_pow]
    rwa [powIdeal, hset] at ha
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨coeff, _, hsum⟩ := hmem
  have hclear : ∀ b : B, ∃ (k : ℕ) (r : A), coeff b * algebraMap A B x ^ k = algebraMap A B r :=
    fun b => IsLocalization.Away.surj x (coeff b)
  choose kfun rfun hkfun using hclear
  let M : ℕ := (Finset.image (fun j => algebraMap A B (t j ^ n j)) S).sup kfun
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.image_empty, Finset.sum_empty] at hsum
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq x (hsum.symm.trans (map_zero _).symm)
    rw [mul_zero] at hk
    exact ⟨k, by rw [hk]; exact Ideal.zero_mem _⟩
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let pre' : B → Fin c := fun b =>
      if h : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b then h.choose else hSne.choose
    let s_el : A := ∑ b ∈ Finset.image (fun j => algebraMap A B (t j ^ n j)) S,
      (rfun b * x ^ (M - kfun b)) * t (pre' b) ^ n (pre' b)
    have hs_mem : s_el ∈ powIdeal t S n := by
      refine Ideal.sum_mem _ fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b := by simpa [Finset.mem_image] using hb
      have hpre_mem : pre' b ∈ S := by
        dsimp only [pre']; rw [dif_pos hex]; exact hex.choose_spec.1
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨pre' b, hpre_mem, rfl⟩)
    have heqB : algebraMap A B (x ^ M * a) = algebraMap A B s_el := by
      rw [map_mul, map_pow, ← hsum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j ^ n j) = b := by simpa [Finset.mem_image] using hb
      have hpre_eq : algebraMap A B (t (pre' b) ^ n (pre' b)) = b := by
        dsimp only [pre']; rw [dif_pos hex]; exact hex.choose_spec.2
      have hkle : kfun b ≤ M := Finset.le_sup hb
      have hpow : algebraMap A B x ^ M =
          algebraMap A B x ^ kfun b * algebraMap A B x ^ (M - kfun b) := by
        rw [← pow_add, Nat.add_sub_cancel' hkle]
      rw [smul_eq_mul, map_mul, map_mul, map_pow, hpre_eq]
      calc algebraMap A B x ^ M * (coeff b * b)
          = (coeff b * algebraMap A B x ^ kfun b) * algebraMap A B x ^ (M - kfun b) * b := by
              rw [hpow]; ring
        _ = algebraMap A B (rfun b) * algebraMap A B x ^ (M - kfun b) * b := by rw [hkfun b]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq x heqB
    refine ⟨m + M, ?_⟩
    rw [pow_add, mul_assoc, hm]
    exact Ideal.mul_mem_left _ (x ^ m) hs_mem

/-- **5-Line Local Cohomology Injectivity:** If `t : Fin (c + 1) → A` is permutably regular,
then `localCohomMod A (t ∘ castSucc) →ₗ[A] localCohomMod (Localization.Away (t (Fin.last c))) _`
is INJECTIVE! -/
theorem localCohomModMap_injective {c : ℕ} {t : Fin (c + 1) → A} (hreg : IsPermRegular A t) :
    Function.Injective
      (localCohomModMap (t ∘ Fin.castSucc) (Localization.Away (t (Fin.last c)))) := by
  let t' : Fin c → A := t ∘ Fin.castSucc
  let x : A := t (Fin.last c)
  let B := Localization.Away x
  have hreg' : IsPermRegular A t' := hreg.comp_emb Fin.castSuccEmb
  have hregB : IsPermRegular B (algebraMap A B ∘ t') := hreg'.localization_away x B
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  induction z using Submodule.Quotient.induction_on with | H r =>
  obtain ⟨m, a, rfl⟩ := exists_mkFrac_eq t' r
  change localCohomModMap t' B (mkMod t' a (fun _ => m)) = 0 at hz
  rw [localCohomModMap_mkMod, mkMod_eq_zero_iff hregB] at hz
  obtain ⟨k, hk⟩ := exists_pow_mul_mem_powIdeal_of_away t' x B Finset.univ (fun _ => m + 1) a hz
  -- Rewrite `powIdeal t' univ (const (m + 1))` as `powIdeal t (univ.erase (Fin.last c)) (const (m + 1))`:
  have hideal : powIdeal t' Finset.univ (fun _ => m + 1) =
      powIdeal t (Finset.univ.erase (Fin.last c)) (fun _ => m + 1) := by
    unfold powIdeal
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_ne_last i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast i => exact ⟨i, rfl⟩
  rw [hideal] at hk
  have ha_mem : a ∈ powIdeal t (Finset.univ.erase (Fin.last c)) (fun _ => m + 1) :=
    hreg.pow_mul_mem_powIdeal (Finset.univ.erase (Fin.last c)) (Fin.last c)
      (Finset.notMem_erase _ _) (fun _ => m + 1) k a hk
  rw [← hideal] at ha_mem
  exact (mkMod_eq_zero_iff hreg' a (fun _ => m)).mpr ha_mem

private lemma locSubMap_id_apply {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) (x : LocSub A t S) :
    locSubMap t (Finset.Subset.refl S) x = x :=
  AlgHom.congr_fun (locSubMap_id t S) x

/-- Base-change chain map `algAugCech A t → algAugCech B (algebraMap A B ∘ t)` in degree `q`. -/
def algAugCechBaseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B] (q : ℕ) :
    algAugCechObj t q →ₗ[A] algAugCechObj (algebraMap A B ∘ t) q where
  toFun f α := locSubBaseChange t B (ordFinset α) (f α)
  map_add' f g := by funext α; exact map_add _ _ _
  map_smul' a f := by
    funext α
    exact map_smul (locSubBaseChange t B (ordFinset α)) a (f α)

lemma algAugCechBaseChange_comm_d {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (q : ℕ) (f : algAugCechObj t q) :
    algAugCechBaseChange t B (q + 1) (algAugCechD t q f) =
      algAugCechD (algebraMap A B ∘ t) q (algAugCechBaseChange t B q f) := by
  funext α
  change locSubBaseChange t B (ordFinset α) (∑ k : Fin (q + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, locSubBaseChange_comp_locSubMap]
  rfl

/-- Helper: top evaluation `algAugCechObj t c →ₗ[A] LocFull A t` at `ordRefl c`. -/
def algAugCechTopEval {c : ℕ} (t : Fin c → A) : algAugCechObj t c →ₗ[A] LocFull A t :=
  (locSubMap t (Finset.subset_univ (ordFinset (ordRefl c)))).toLinearMap.comp
    (LinearMap.proj (ordRefl c))

/-- Helper: `algAugCechTopEval` sends `Im(d_{c-1})` onto `localCohomSub A t`! -/
lemma algAugCechTopEval_mem_localCohomSub_iff {c : ℕ} (t : Fin (c + 1) → A)
    (f : algAugCechObj t (c + 1)) :
    algAugCechTopEval t f ∈ localCohomSub A t ↔
      ∃ g : algAugCechObj t c, algAugCechD t c g = f := by
  constructor
  · intro hmem
    have hsup : localCohomSub A t =
        (Finset.univ : Finset (Fin (c + 1))).sup (fun i =>
          LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) := by
      simp [localCohomSub, Finset.sup_eq_iSup]
    rw [hsup] at hmem
    have hgen : ∀ (F : Finset (Fin (c + 1))) (z : LocFull A t),
        z ∈ F.sup (fun i =>
          LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) →
        ∃ y : (i : Fin (c + 1)) → LocSub A t (Finset.univ.erase i),
          z = ∑ i ∈ F, locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro z hz; simp only [Finset.sup_empty, Submodule.mem_bot] at hz
        exact ⟨fun _ => 0, by simp [hz]⟩
      | insert i₀ F' hi₀ ih =>
        intro z hz
        rw [Finset.sup_insert, Submodule.mem_sup] at hz
        obtain ⟨u, ⟨y₀, hy₀⟩, v, hv, rfl⟩ := hz
        obtain ⟨y', hy'⟩ := ih v hv
        classical
        refine ⟨fun i => if h : i = i₀ then h ▸ y₀ else y' i, ?_⟩
        rw [Finset.sum_insert hi₀]
        dsimp only
        change locSubMap t (Finset.subset_univ (Finset.univ.erase i₀)) y₀ = u at hy₀
        rw [dif_pos rfl, hy', hy₀]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
        rw [dif_neg hne]
    obtain ⟨y, hy⟩ := hgen Finset.univ _ hmem
    let g : algAugCechObj t c := fun α =>
      let hk := exists_finSuccAboveEmb_eq α
      let k := hk.choose
      have hsub : Finset.univ.erase k ⊆ ordFinset α := by
        rw [hk.choose_spec, ordFinset_finSuccAboveEmb]
      locSubMap t hsub ((-1 : ℤ) ^ k.1 • y k)
    refine ⟨g, ?_⟩
    funext α
    have hα := ordEmb_fin_self_eq_refl α
    subst hα
    have htop : algAugCechTopEval t (algAugCechD t c g) = algAugCechTopEval t f := by
      rw [hy]
      change locSubMap t (Finset.subset_univ _) (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
          locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      rw [map_zsmul]
      have hrew_k : locSubMap t (Finset.subset_univ _)
            (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) =
          locSubMap t (Finset.subset_univ (ordFinset (finSuccAboveEmb k))) (g (finSuccAboveEmb k)) := by
        rw [← AlgHom.comp_apply, locSubMap_comp]
        exact locSubMap_ordFace_congr t g hface_k _ _
      rw [hrew_k]
      dsimp only [g]
      have hk_eq : (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose = k := by
        have hspec := (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec
        have hfin := congrArg ordFinset hspec
        rw [ordFinset_finSuccAboveEmb, ordFinset_finSuccAboveEmb] at hfin
        by_contra hne
        have hmem_l : k ∈ Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k⟩
        rw [← hfin] at hmem_l
        exact (Finset.mem_erase.mp hmem_l).1 rfl
      have hmap_k :
          locSubMap t (Finset.subset_univ (ordFinset (finSuccAboveEmb k)))
            (locSubMap t (show Finset.univ.erase (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose ⊆
                ordFinset (finSuccAboveEmb k) by
                  intro x hx
                  rw [(exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose_spec, ordFinset_finSuccAboveEmb]
                  exact Finset.mem_erase.mpr (Finset.mem_erase.mp hx))
              ((-1 : ℤ) ^ (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose.1 •
                y (exists_finSuccAboveEmb_eq (finSuccAboveEmb k)).choose)) =
          locSubMap t (Finset.subset_univ (Finset.univ.erase k)) ((-1 : ℤ) ^ k.1 • y k) := by
        rw [← AlgHom.comp_apply, locSubMap_comp]
        have haux : ∀ (k' : Fin (c + 1)) (hk' : k' = k) (hsub : Finset.univ.erase k' ⊆ Finset.univ),
            locSubMap t hsub ((-1 : ℤ) ^ k'.1 • y k') =
            locSubMap t (Finset.subset_univ (Finset.univ.erase k)) ((-1 : ℤ) ^ k.1 • y k) := by
          intro k' hk' hsub; subst hk'; rfl
        exact haux _ hk_eq _
      rw [hmap_k, map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
    have hinv := congrArg (locSubMap t (ordFinset_refl (c + 1)).ge) htop
    change locSubMap t (ordFinset_refl (c + 1)).ge (locSubMap t (Finset.subset_univ _) (algAugCechD t c g (ordRefl (c + 1)))) =
      locSubMap t (ordFinset_refl (c + 1)).ge (locSubMap t (Finset.subset_univ _) (f (ordRefl (c + 1)))) at hinv
    rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id_apply,
        ← AlgHom.comp_apply, locSubMap_comp, locSubMap_id_apply] at hinv
    exact hinv
  · rintro ⟨g, rfl⟩
    change locSubMap t (Finset.subset_univ _) (∑ k : Fin (c + 1), (-1 : ℤ) ^ k.1 •
        locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) ∈
      localCohomSub A t
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_zsmul]
    have hmem_term : locSubMap t (Finset.subset_univ _)
          (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) ∈
        localCohomSub A t := by
      have hface_k : ordFace k (ordRefl (c + 1)) = finSuccAboveEmb k := by ext j; rfl
      have hfac : locSubMap t (Finset.subset_univ _)
            (locSubMap t (ordFinset_ordFace_subset k (ordRefl (c + 1))) (g (ordFace k (ordRefl (c + 1))))) =
          locSubMap t (Finset.subset_univ (Finset.univ.erase k))
            (locSubMap t (ordFinset_finSuccAboveEmb k).le (g (finSuccAboveEmb k))) := by
        rw [← AlgHom.comp_apply, locSubMap_comp, ← AlgHom.comp_apply, locSubMap_comp]
        exact locSubMap_ordFace_congr t g hface_k _ _
      rw [hfac]
      exact le_iSup
        (fun j : Fin (c + 1) => LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
        k ⟨locSubMap t (ordFinset_finSuccAboveEmb k).le (g (finSuccAboveEmb k)), rfl⟩
    rcases neg_one_pow_eq_or ℤ k.1 with h1 | h1
    · rw [h1, one_zsmul]; exact hmem_term
    · rw [h1, neg_one_zsmul]; exact Submodule.neg_mem _ hmem_term

/-- Naturality of `algAugCechTopEval` under base change `A → B`. -/
lemma algAugCechTopEval_baseChange {c : ℕ} (t : Fin c → A) (B : Type u) [CommRing B] [Algebra A B]
    (f : algAugCechObj t c) :
    locSubBaseChange t B Finset.univ (algAugCechTopEval t f) =
      algAugCechTopEval (algebraMap A B ∘ t) (algAugCechBaseChange t B c f) :=
  locSubBaseChange_comp_locSubMap t B (Finset.subset_univ (ordFinset (ordRefl c))) (f (ordRefl c))

end AlgAugCechDefs

end HodgeComputer.CechDeRham


