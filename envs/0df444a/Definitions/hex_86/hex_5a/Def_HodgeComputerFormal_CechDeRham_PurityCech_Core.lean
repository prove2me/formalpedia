-- Prove2me | Definitions.hex_86.hex_5a.Def_HodgeComputerFormal_CechDeRham_PurityCech_Core
-- name    : HodgeComputerFormal_CechDeRham_PurityCech_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:02:45.422493+00:00
-- url     : https://prove2.me/theorems/865a2a76-fade-5af2-acef-5a44924d3505
-- title:
--   HodgeComputer definitions: CechDeRham PurityCech Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityCech_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityCech.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section OrdTuplesCore

lemma zsmul_sum {G : Type*} [AddCommGroup G] {ι : Type*} (S : Finset ι) (z : ℤ) (f : ι → G) :
    z • ∑ i ∈ S, f i = ∑ i ∈ S, z • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, ih]

def ordRefl (c : ℕ) : Fin c ↪o Fin c :=
  OrderEmbedding.ofStrictMono id strictMono_id

@[simp]
lemma ordRefl_apply (c : ℕ) (i : Fin c) : ordRefl c i = i := rfl

/-- Finset image of a strictly increasing `q`-tuple `α : Fin q ↪o Fin c`. -/
def ordFinset {c q : ℕ} (α : Fin q ↪o Fin c) : Finset (Fin c) :=
  Finset.univ.image α

/-- Strictly increasing embedding `Fin q ↪o Fin (q + 1)` omitting `k`. -/
def finSuccAboveEmb {q : ℕ} (k : Fin (q + 1)) : Fin q ↪o Fin (q + 1) :=
  OrderEmbedding.ofStrictMono k.succAbove (Fin.strictMono_succAbove k)

@[simp]
lemma finSuccAboveEmb_apply {q : ℕ} (k : Fin (q + 1)) (j : Fin q) :
    finSuccAboveEmb k j = k.succAbove j := rfl

/-- Strictly increasing embedding `Fin c ↪o Fin (c + 1)` via `Fin.castSucc`. -/
def finCastSuccEmb (c : ℕ) : Fin c ↪o Fin (c + 1) :=
  OrderEmbedding.ofStrictMono Fin.castSucc Fin.strictMono_castSucc

@[simp]
lemma finCastSuccEmb_apply (c : ℕ) (i : Fin c) :
    finCastSuccEmb c i = i.castSucc := rfl

/-- `k`-th face of `α : Fin (q + 1) ↪o Fin c`: omit index `k`. -/
def ordFace {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) : Fin q ↪o Fin c :=
  (finSuccAboveEmb k).trans α

@[simp]
lemma ordFace_apply {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) (j : Fin q) :
    ordFace k α j = α (k.succAbove j) := rfl

lemma ordFinset_ordFace_subset {c q : ℕ} (k : Fin (q + 1)) (α : Fin (q + 1) ↪o Fin c) :
    ordFinset (ordFace k α) ⊆ ordFinset α := by
  intro i hi
  rw [ordFinset, Finset.mem_image] at hi ⊢
  obtain ⟨j, _, rfl⟩ := hi
  exact ⟨k.succAbove j, Finset.mem_univ _, rfl⟩

/-- Unique `0`-tuple `Fin 0 ↪o Fin c`. -/
def ordEmpty (c : ℕ) : Fin 0 ↪o Fin c :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun a => a.elim0)

lemma ordEmpty_unique {c : ℕ} (α : Fin 0 ↪o Fin c) : α = ordEmpty c := by
  ext j; exact j.elim0

lemma ordFinset_ordEmpty (c : ℕ) : ordFinset (ordEmpty c) = ∅ := by
  ext i; simp [ordFinset]

/-- Any strictly increasing `α : Fin c ↪o Fin c` equals `ordRefl c`. -/
lemma ordEmb_fin_self_eq_refl {c : ℕ} (α : Fin c ↪o Fin c) :
    α = ordRefl c := by
  have hge : ∀ i : Fin c, i.1 ≤ (α i).1 := by
    intro i
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : α ⟨m, by omega⟩ < α ⟨m + 1, hn⟩ := α.strictMono (by show m < m + 1; omega)
      have h1 : m ≤ (α ⟨m, by omega⟩).1 := ih (by omega)
      have h2 : (α ⟨m, by omega⟩).1 < (α ⟨m + 1, hn⟩).1 := hlt
      change m + 1 ≤ (α ⟨m + 1, hn⟩).1
      omega
  have hle : ∀ d : ℕ, ∀ i : Fin c, c - 1 - i.1 = d → (α i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h1 := i.2
      have h2 := (α i).2
      omega
    | succ d' ih =>
      intro i hi
      have hi1 : i.1 + 1 < c := by have := i.2; omega
      let i' : Fin c := ⟨i.1 + 1, hi1⟩
      have hlt : α i < α i' := α.strictMono (by show i.1 < i.1 + 1; omega)
      have h1 : (α i').1 ≤ i.1 + 1 := ih i' (by dsimp only [i']; omega)
      have h2 : (α i).1 < (α i').1 := hlt
      omega
  ext i
  exact le_antisymm (hle (c - 1 - i.1) i rfl) (hge i)

lemma ordFinset_refl (c : ℕ) : ordFinset (ordRefl c) = Finset.univ := by
  ext i; simp [ordFinset]

lemma ordFinset_finSuccAboveEmb {c : ℕ} (k : Fin (c + 1)) :
    ordFinset (finSuccAboveEmb k) = Finset.univ.erase k := by
  ext i
  simp only [ordFinset, Finset.mem_image, Finset.mem_univ, true_and, finSuccAboveEmb_apply,
    Finset.mem_erase, and_true]
  constructor
  · rintro ⟨j, rfl⟩; exact Fin.succAbove_ne k j
  · intro hi; exact Fin.exists_succAbove_eq hi

/-- Any `OrderEmbedding` `Fin q ↪o Fin c` is uniquely determined by its finset image. -/
lemma ordEmb_eq_of_ordFinset_eq {c q : ℕ} {α β : Fin q ↪o Fin c}
    (h : ordFinset α = ordFinset β) : α = β := by
  have hmem : ∀ j : Fin q, ∃ k : Fin q, β k = α j := fun j => by
    have hj : α j ∈ ordFinset β := h ▸ Finset.mem_image_of_mem α (Finset.mem_univ j)
    simpa [ordFinset] using hj
  have hmem' : ∀ j : Fin q, ∃ k : Fin q, α k = β j := fun j => by
    have hj : β j ∈ ordFinset α := h.symm ▸ Finset.mem_image_of_mem β (Finset.mem_univ j)
    simpa [ordFinset] using hj
  have hle_both : ∀ n : ℕ, ∀ (hn : n < q), α ⟨n, hn⟩ = β ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have h1 : α ⟨n, hn⟩ ≤ β ⟨n, hn⟩ := by
        obtain ⟨k, hk⟩ := hmem' ⟨n, hn⟩
        by_contra hgt
        push Not at hgt
        have hlt : k < ⟨n, hn⟩ := by
          by_contra hge
          push Not at hge
          have : α ⟨n, hn⟩ ≤ α k := α.monotone hge
          rw [hk] at this
          exact not_le_of_gt hgt this
        have hkeq : α k = β k := ih k.1 hlt k.2
        rw [hk] at hkeq
        have := β.injective hkeq
        exact ne_of_lt hlt this.symm
      have h2 : β ⟨n, hn⟩ ≤ α ⟨n, hn⟩ := by
        obtain ⟨k, hk⟩ := hmem ⟨n, hn⟩
        by_contra hgt
        push Not at hgt
        have hlt : k < ⟨n, hn⟩ := by
          by_contra hge
          push Not at hge
          have : β ⟨n, hn⟩ ≤ β k := β.monotone hge
          rw [hk] at this
          exact not_le_of_gt hgt this
        have hkeq : α k = β k := ih k.1 hlt k.2
        rw [hk] at hkeq
        have := α.injective hkeq
        exact ne_of_lt hlt this
      exact le_antisymm h1 h2
  ext ⟨n, hn⟩
  exact congrArg Fin.val (hle_both n hn)

/-- Every `α : Fin c ↪o Fin (c + 1)` is `finSuccAboveEmb k` for a unique `k : Fin (c + 1)`. -/
lemma exists_finSuccAboveEmb_eq {c : ℕ} (α : Fin c ↪o Fin (c + 1)) :
    ∃ k : Fin (c + 1), α = finSuccAboveEmb k := by
  have hcard : (Finset.univ \ ordFinset α).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        ordFinset, Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  refine ⟨k, ordEmb_eq_of_ordFinset_eq ?_⟩
  rw [ordFinset_finSuccAboveEmb]
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hi hEq
    rw [hEq] at hi
    have hkmem : k ∈ Finset.univ \ ordFinset α := by rw [hk]; exact Finset.mem_singleton_self k
    exact (Finset.mem_sdiff.mp hkmem).2 hi
  · intro hne
    by_contra hnot
    have himem : i ∈ Finset.univ \ ordFinset α := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
    rw [hk, Finset.mem_singleton] at himem
    exact hne himem

/-- There is no `OrderEmbedding` `Fin q ↪o Fin c` when `c < q`. -/
lemma isEmpty_ordEmb_of_lt {c q : ℕ} (h : c < q) : IsEmpty (Fin q ↪o Fin c) := by
  refine ⟨fun α => ?_⟩
  have hle : q ≤ c := by
    have hc := Finset.card_le_card (Finset.subset_univ (ordFinset α))
    rw [ordFinset, Finset.card_image_of_injective _ α.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc
  omega

/-- Simplicial identity for `ordFace`: if `j.castSucc < k`, then
`ordFace j (ordFace k α) = ordFace (k.pred ...) (ordFace j.castSucc α)`. -/
lemma ordFace_ordFace_of_lt {c q : ℕ} (α : Fin (q + 2) ↪o Fin c)
    (k : Fin (q + 2)) (j : Fin (q + 1)) (h : j.castSucc < k) :
    ordFace j (ordFace k α) =
      ordFace (k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h))) (ordFace j.castSucc α) := by
  ext r
  simp only [ordFace_apply]
  congr 1
  apply Fin.ext
  have hlt : j.1 < k.1 := h
  by_cases h1 : r.1 < j.1
  · have hrj : r.castSucc < j := h1
    have hrk : r.castSucc.castSucc < k := by change r.1 < k.1; omega
    have hrkp : r.castSucc < k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) := by
      change r.1 < k.1 - 1; omega
    rw [Fin.succAbove_of_castSucc_lt j r hrj, Fin.succAbove_of_castSucc_lt k r.castSucc hrk,
        Fin.succAbove_of_castSucc_lt _ r hrkp, Fin.succAbove_of_castSucc_lt j.castSucc r.castSucc hrj]
  · have hjr : j ≤ r.castSucc := by change j.1 ≤ r.1; omega
    rw [Fin.succAbove_of_le_castSucc j r hjr]
    by_cases h2 : r.1 + 1 < k.1
    · have hrk : r.succ.castSucc < k := h2
      have hrkp : r.castSucc < k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) := by
        change r.1 < k.1 - 1; omega
      have hjr' : j.castSucc ≤ r.castSucc.castSucc := hjr
      rw [Fin.succAbove_of_castSucc_lt k r.succ hrk,
          Fin.succAbove_of_castSucc_lt _ r hrkp,
          Fin.succAbove_of_le_castSucc j.castSucc r.castSucc hjr']
      rfl
    · have hkr : k ≤ r.succ.castSucc := by change k.1 ≤ r.1 + 1; omega
      have hkpr : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)) ≤ r.castSucc := by
        change k.1 - 1 ≤ r.1; omega
      have hjr' : j.castSucc ≤ r.succ.castSucc := by change j.1 ≤ r.1 + 1; omega
      rw [Fin.succAbove_of_le_castSucc k r.succ hkr,
          Fin.succAbove_of_le_castSucc _ r hkpr,
          Fin.succAbove_of_le_castSucc j.castSucc r.succ hjr']

end OrdTuplesCore

section AlgPurityBicomplexCore

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

abbrev algCechDeRhamObj (K : Type u) [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) (p q : ℕ) : Type u :=
  (α : Fin q ↪o Fin c) → deRhamModule K (LocSub A t (ordFinset α)) p

private lemma deRhamMap_ordFace_congr {c p q : ℕ} (t : Fin c → A) (f : algCechDeRhamObj K t p q)
    {α β : Fin q ↪o Fin c} (h : α = β) {T : Finset (Fin c)}
    (h1 : ordFinset α ⊆ T) (h2 : ordFinset β ⊆ T) :
    deRhamMap (locSubMapK (K := K) t h1) p (f α) = deRhamMap (locSubMapK (K := K) t h2) p (f β) := by
  subst h; rfl

/-- Horizontal differential (exterior derivative `deRhamDiff`). -/
def algCechDeRhamDH {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    algCechDeRhamObj K t p q →ₗ[K] algCechDeRhamObj K t (p + 1) q where
  toFun f α := deRhamDiff K (LocSub A t (ordFinset α)) p (f α)
  map_add' f g := by funext α; exact map_add (deRhamDiff K _ p) (f α) (g α)
  map_smul' k f := by funext α; exact map_smul (deRhamDiff K _ p) k (f α)

/-- Vertical differential (alternating Čech differential on `Ω^p`). -/
def algCechDeRhamDV {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    algCechDeRhamObj K t p q →ₗ[K] algCechDeRhamObj K t p (q + 1) where
  toFun f α :=
    ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (f (ordFace k α))
  map_add' f g := by
    funext α; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' k f := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_comm]

lemma algCechDeRhamDH_comp {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDH (K := K) t (p + 1) q).comp (algCechDeRhamDH (K := K) t p q) = 0 := by
  refine LinearMap.ext fun f => ?_
  funext α
  exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (LocSub A t (ordFinset α)) p) (f α)

lemma algCechDeRhamDV_comp {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDV (K := K) t p (q + 1)).comp (algCechDeRhamDV (K := K) t p q) = 0 := by
  classical
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) p
            (f (ordFace j (ordFace k α)))) = 0
  let T : Fin (q + 2) × Fin (q + 1) → deRhamModule K (LocSub A t (ordFinset α)) p := fun pair =>
    (-1 : ℤ) ^ (pair.1.1 + pair.2.1) •
      deRhamMap (locSubMapK (K := K) t
        ((ordFinset_ordFace_subset pair.2 (ordFace pair.1 α)).trans (ordFinset_ordFace_subset pair.1 α))) p
        (f (ordFace pair.2 (ordFace pair.1 α)))
  have hrew : (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.1 •
          deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) p
            (f (ordFace j (ordFace k α))))) =
      ∑ pair : Fin (q + 2) × Fin (q + 1), T pair := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, zsmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T]
    rw [map_zsmul, ← mul_zsmul, ← pow_add, ← LinearMap.comp_apply, ← deRhamMap_comp]
    have hcomp :
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).comp
          (locSubMapK (K := K) t (ordFinset_ordFace_subset j (ordFace k α))) =
        locSubMapK (K := K) t ((ordFinset_ordFace_subset j (ordFace k α)).trans (ordFinset_ordFace_subset k α)) :=
      AlgHom.ext fun u => AlgHom.congr_fun
        (locSubMap_comp t (ordFinset_ordFace_subset j (ordFace k α)) (ordFinset_ordFace_subset k α)) u
    rw [hcomp]
  rw [hrew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun pair : Fin (q + 2) × Fin (q + 1) => pair.2.castSucc < pair.1)]
  have hneg : ∑ pair ∈ Finset.univ.filter (fun pair : Fin (q + 2) × Fin (q + 1) => pair.2.castSucc < pair.1), T pair =
      - ∑ pair ∈ Finset.univ.filter (fun pair : Fin (q + 2) × Fin (q + 1) => ¬ pair.2.castSucc < pair.1), T pair := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun pair hp => (pair.2.castSucc, pair.1.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hp).2))))
      (fun pair hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun p' hp' => ?_) (fun pair hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hlt : pair.2.1 < pair.1.1 := (Finset.mem_filter.mp hp).2
      change pair.2.1 ≤ pair.1.1 - 1; omega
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
    · have hlt : pair.2.castSucc < pair.1 := (Finset.mem_filter.mp hp).2
      dsimp only [T]
      have hface := ordFace_ordFace_of_lt α pair.1 pair.2 hlt
      have hmap := deRhamMap_ordFace_congr (K := K) t f hface
        ((ordFinset_ordFace_subset pair.2 (ordFace pair.1 α)).trans (ordFinset_ordFace_subset pair.1 α))
        ((ordFinset_ordFace_subset _ (ordFace pair.2.castSucc α)).trans (ordFinset_ordFace_subset pair.2.castSucc α))
      have hlt' : pair.2.1 < pair.1.1 := hlt
      have hp1_ne : pair.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hlt'; omega
      let m := pair.2.1 + (pair.1.1 - 1)
      have hm1 : pair.1.1 + pair.2.1 = m + 1 := by omega
      have hm2 : pair.2.1 + (pair.1.pred hp1_ne).1 = m := by simp [m]
      have hpow : (-1 : ℤ) ^ (pair.1.1 + pair.2.1) =
          -((-1 : ℤ) ^ (pair.2.castSucc.1 + (pair.1.pred hp1_ne).1)) := by
        rw [hm1, Fin.val_castSucc, hm2, pow_succ, mul_neg_one]
      exact (congrArg₂ (· • ·) hpow hmap).trans (neg_zsmul _ _)
  rw [hneg, neg_add_cancel]

lemma algCechDeRham_comm {c : ℕ} (t : Fin c → A) (p q : ℕ) :
    (algCechDeRhamDV (K := K) t (p + 1) q).comp (algCechDeRhamDH (K := K) t p q) =
      (algCechDeRhamDH (K := K) t p (q + 1)).comp (algCechDeRhamDV (K := K) t p q) := by
  refine LinearMap.ext fun f => ?_
  funext α
  change ∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) (p + 1)
        (deRhamDiff K _ p (f (ordFace k α))) =
    deRhamDiff K _ p (∑ k : Fin (q + 1), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p (f (ordFace k α)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, deRhamMap_diff]

/-- The algebraic Čech–de Rham bicomplex `algCechDeRhamBicomplex K A t : KBicomplex K`. -/
def algCechDeRhamBicomplex (K : Type u) [Field K] (A : Type u) [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) : KBicomplex.{u, u} K where
  obj p q := algCechDeRhamObj K t p q
  dH p q := algCechDeRhamDH (K := K) t p q
  dV p q := algCechDeRhamDV (K := K) t p q
  dH_dH p q := algCechDeRhamDH_comp (K := K) t p q
  dV_dV p q := algCechDeRhamDV_comp (K := K) t p q
  comm p q := algCechDeRham_comm (K := K) t p q

end AlgPurityBicomplexCore

end HodgeComputer.CechDeRham


