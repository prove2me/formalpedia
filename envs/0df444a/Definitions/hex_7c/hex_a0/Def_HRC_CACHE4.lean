-- Prove2me | Definitions.hex_7c.hex_a0.Def_HRC_CACHE4
-- name    : HRC_CACHE4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:34:30.5636+00:00
-- url     : https://prove2.me/theorems/7ca0994a-988b-53fb-8d9c-db4d66fbc4fa
-- title:
--   Hypergraph recovery library, part CACHE4 (CACHE, CORE)
-- statement:
--   Part `HRC_CACHE4` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CACHE.RegVal`: CACHE / RegVal — register values of a valid stream are the box sketches of the true pair vector
--
--   - `Solutions.CACHE.Layout`: CACHE / Layout — box selection, register blocks of a box, and their decoding
--
--   - `Solutions.CACHE.Params`: CACHE / Params — concrete parameters (polynomial in `n, r, k`) and the arithmetic of `ε ≤ 1/32`
--
--   - `Solutions.CACHE.Boxes`: CACHE / Boxes — the concrete stage boxes and the final forest box
--
--   - `Solutions.CACHE.Coins`: CACHE / Coins — the coin list of the cache and its parser
--
--   - `Solutions.CACHE.Comp`: CACHE / Comp — **the fixed pair cache as a CORE component** (`cacheComp'`, `cache_spec'`)
--
--   - `Solutions.CACHE.CoinBound`: CACHE / CoinBound — **explicit coin count of the cache: `Õ(n r k)`**
--
--   - `Solutions.CORE.Stub`: CORE / Stub — the cache component (fork CACHE, finished): `cacheComp := CACHE.cacheComp'`.
--
--   It builds on the parts `HRC_CACHE2`, `HRC_CACHE3`, `HRC_CORE2`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_f9.hex_10.Def_HypRecov_IsValidStream
import Definitions.hex_a7.hex_90.Def_HRC_CACHE2
import Definitions.hex_f3.hex_e3.Def_HRC_CACHE3
import Definitions.hex_a3.hex_e4.Def_HRC_CORE2

section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.ALG.M HypRecov.MEAS HypRecov.GF
variable {F : Type} [Field F] [DecidableEq F]
def pairSumL {M : Type*} [AddCommMonoid M] (A : List ℕ) (c : ℕ × ℕ → M) : M :=
  (A.map (fun a => (A.map (fun b => if a < b then c (a, b) else 0)).sum)).sum
def gS2 (p r q : ℕ) (c : ℕ × ℕ → ZMod p) (A : List ℕ) : ℕ :=
  (pairSumL A c * ((((r - 2).choose (q - 2) : ℕ) : ZMod p))⁻¹).val
def fP2 (n : ℕ) (elt : ℕ → F) (t : List F) (c m : ℕ) (cp : ℕ × ℕ → Fin m → F)
    (C : List (Fin n)) : F :=
  pairSumL (C.map Fin.val) (fun f => ∑ j : Fin m, cp f j * momN c (tripL n elt t f (C.map Fin.val)) j)
def gP2 (n r q : ℕ) {ℓ : ℕ} (ι : F →+ (Fin ℓ → ZMod 2)) (elt : ℕ → F) (tl : List F) (c m : ℕ)
    (cp : ℕ × ℕ → Fin m → F) (t : ℕ) (A : List ℕ) : ℕ :=
  if ht : t < ℓ then
    (gLiftL r q ι (fP2 n elt tl c m cp) (ORC.toFinL n A) ⟨t, ht⟩).val
  else 0
theorem pairSumL_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (C : List (Fin n)) (hC : C.Nodup)
    (c : ℕ × ℕ → M) :
    pairSumL (C.map Fin.val) c =
      ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ u ∈ C.toFinset ∧ v ∈ C.toFinset then c (u.val, v.val) else 0 := by
  classical
  unfold pairSumL
  rw [List.map_map]
  have h1 : ∀ u : Fin n, ((C.map Fin.val).map (fun b => if u.val < b then c (u.val, b) else 0)).sum =
      ∑ v ∈ C.toFinset, if u < v then c (u.val, v.val) else 0 := by
    intro u
    rw [List.map_map, ← List.sum_toFinset _ hC]
    rfl
  simp only [Function.comp_def, h1]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ C.toFinset),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun u => u ∉ C.toFinset)) (fun u hu => by
      rw [Finset.mem_filter] at hu
      apply Finset.sum_eq_zero; intro v _; rw [if_neg (fun h => hu.2 h.2.1)]), add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← List.sum_toFinset _ hC]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ C.toFinset),
    Finset.sum_eq_zero (s := Finset.univ.filter (fun v => v ∉ C.toFinset)) (fun v hv => by
      rw [Finset.mem_filter] at hv
      rw [if_neg (fun h => hv.2 h.2.2)]), add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases huv : u < v
  · rw [if_pos huv, if_pos ⟨huv, hu, hv⟩]
  · rw [if_neg huv, if_neg (fun h => huv h.1)]
theorem tagL_ofFn_list {n : ℕ} (tf : Fin n → F) (C : List (Fin n)) (hC : C.Nodup) :
    tagL (List.ofFn tf) (C.map Fin.val) = tagF tf C.toFinset := by
  unfold tagL tagF
  rw [List.map_map, ← List.sum_toFinset _ hC]
  apply Finset.sum_congr rfl
  intro v _
  simp [List.getD_eq_getElem?_getD, v.2]
theorem tripL_list {n : ℕ} (elt : ℕ → F) (tf : Fin n → F) (f : ℕ × ℕ) (C : List (Fin n))
    (hC : C.Nodup) : tripL n elt (List.ofFn tf) f (C.map Fin.val) = tripF n elt tf f C.toFinset := by
  unfold tripL tripF betaL betaF
  rw [tagL_ofFn_list tf C hC, List.map_map, List.map_map, ← List.sum_toFinset _ hC,
    ← List.sum_toFinset _ hC]
  rfl
theorem fP2_eq {n : ℕ} (elt : ℕ → F) (tf : Fin n → F) (c m : ℕ) (cp : ℕ × ℕ → Fin m → F)
    (C : List (Fin n)) (hC : C.Nodup) :
    fP2 n elt (List.ofFn tf) c m cp C = FnP n elt tf c m cp C.toFinset := by
  unfold fP2 FnP
  rw [pairSumL_eq C hC]
  simp only [tripL_list elt tf _ C hC]
theorem sum_fin_pairs {M : Type*} [AddCommMonoid M] {n : ℕ} (X : Finset (Fin n)) (g : ℕ × ℕ → M) :
    (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ u ∈ X ∧ v ∈ X then g (u.val, v.val) else 0) =
      ∑ f ∈ pairsF n, if f.1 ∈ canon X ∧ f.2 ∈ canon X then g f else 0 := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun u v => if u < v ∧ u ∈ X ∧ v ∈ X then g (u.val, v.val) else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij (fun x : Fin n × Fin n => (x.1.val, x.2.val))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, mem_pairsF, mem_canon_iff]
    exact ⟨⟨hx.1, x.2.2⟩, hx.2.1, hx.2.2⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2)
  · intro f hf
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_pairsF] at hf
    have h1 : f.1 < n := by omega
    refine ⟨(⟨f.1, h1⟩, ⟨f.2, hf.1.2⟩), ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨Fin.mk_lt_mk.2 hf.1.1, ?_, ?_⟩
    · exact (mem_canon_iff X ⟨f.1, h1⟩).1 hf.2.1
    · exact (mem_canon_iff X ⟨f.2, hf.1.2⟩).1 hf.2.2
  · intro x _; rfl
theorem canon_eq_map_toFinL {n : ℕ} (B : Finset (Fin n)) :
    canon B = (ORC.toFinL n (canon B)).map Fin.val := by
  unfold ORC.toFinL
  rw [List.map_filterMap]
  calc canon B = (canon B).filterMap some := List.filterMap_some.symm
    _ = _ := List.filterMap_congr (fun a ha => by rw [dif_pos (lt_of_mem_canon ha)]; rfl)
theorem pairSumL_canon {M : Type*} [AddCommMonoid M] {n : ℕ} (B : Finset (Fin n)) (c : ℕ × ℕ → M) :
    pairSumL (canon B) c = ∑ f ∈ pairsF n, if f.1 ∈ canon B ∧ f.2 ∈ canon B then c f else 0 := by
  rw [canon_eq_map_toFinL B, pairSumL_eq _ (ORC.nodup_toFinL_canon B), ORC.toFinset_toFinL_canon,
    ← canon_eq_map_toFinL B, sum_fin_pairs]
omit [DecidableEq F] in
theorem sum_FnP {n : ℕ} (elt : ℕ → F) (tf : Fin n → F) (c : ℕ) (cp : ℕ × ℕ → Fin (4 * c) → F)
    (E : Finset (Finset (Fin n))) :
    ∑ e ∈ E, FnP n elt tf c (4 * c) cp e =
      ∑ f ∈ pairsF n, ∑ j, cp f j * payF n elt tf c E f j := by
  classical
  have hF : ∀ e, FnP n elt tf c (4 * c) cp e = ∑ f ∈ pairsF n,
      if f.1 ∈ canon e ∧ f.2 ∈ canon e then ∑ j, cp f j * momN c (tripF n elt tf f e) j else 0 :=
    fun e => sum_fin_pairs e (fun f => ∑ j, cp f j * momN c (tripF n elt tf f e) j)
  rw [Finset.sum_congr rfl (fun e _ => hF e)]
  unfold payF
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Lf
  rw [Finset.sum_filter]
theorem net_eq_yOf' {n r q : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ) (B : Finset (Fin n))
    (hB : B.card = q) : net σ B = HypRecov.MEAS.yOf r (indF E) B := by
  rw [hσ.2 B hB]
  unfold HypRecov.MEAS.yOf indF
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨he, hBe⟩; exact ⟨⟨hE e he, hBe⟩, he⟩
  · rintro ⟨⟨-, hBe⟩, he⟩; exact ⟨he, hBe⟩
theorem regV_gS2 {n p r q : ℕ} (hp : p.Prime) (hrp : r < p) (hq : 2 ≤ q) (hqr : q ≤ r)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E q σ) (c : ℕ × ℕ → ZMod p) :
    ((CORE.regV q p (gS2 p r q c) (net σ) : ℕ) : ZMod p) = ∑ f ∈ pairsF n, c f * (wN E f : ZMod p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set Ci : ZMod p := ((((r - 2).choose (q - 2) : ℕ) : ZMod p))⁻¹ with hCi
  have hC : (((r - 2).choose (q - 2) : ℕ) : ZMod p) * Ci = 1 :=
    mul_inv_cancel₀ (FIN.choose_ne_zero_mod hp hrp hqr)
  rw [CORE.cast_regV]
  push_cast
  have h1 : ∀ B : Finset (Fin n), ((net σ B : ℤ) : ZMod p) *
      (if B.card = q then ((gS2 p r q c (canon B) : ℕ) : ZMod p) else 0) =
      ∑ f ∈ pairsF n, c f * Ci *
        (if B.card = q ∧ f.1 ∈ canon B ∧ f.2 ∈ canon B then ((net σ B : ℤ) : ZMod p) else 0) := by
    intro B
    split_ifs with hB
    · rw [gS2, ZMod.natCast_zmod_val, pairSumL_canon, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f.1 ∈ canon B ∧ f.2 ∈ canon B
      · rw [if_pos hf, if_pos ⟨hB, hf⟩]; ring
      · rw [if_neg hf, if_neg (fun h => hf h.2)]; ring
    · rw [mul_zero]
      symm; apply Finset.sum_eq_zero; intro f _; rw [if_neg (fun h => hB h.1), mul_zero]
  rw [Finset.sum_congr rfl (fun B _ => h1 B), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨hlt, hfn⟩ := mem_pairsF.1 hf
  have hfn1 : f.1 < n := by omega
  rw [← Finset.mul_sum]
  have h2 : ∑ B : Finset (Fin n),
      (if B.card = q ∧ f.1 ∈ canon B ∧ f.2 ∈ canon B then ((net σ B : ℤ) : ZMod p) else 0) =
      ∑ A ∈ (Finset.univ.powersetCard q).filter
        (fun A => (⟨f.1, hfn1⟩ : Fin n) ∈ A ∧ (⟨f.2, hfn⟩ : Fin n) ∈ A), ((net σ A : ℤ) : ZMod p) := by
    rw [Finset.sum_filter, ORC.powersetCard_univ_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    have e1 := mem_canon_iff B ⟨f.1, hfn1⟩
    have e2 := mem_canon_iff B ⟨f.2, hfn⟩
    simp only at e1 e2
    by_cases hB : B.card = q <;> simp [hB, e1, e2]
  rw [h2, FIN.sum_net_eq E hE σ hσ ⟨f.1, hfn1⟩ ⟨f.2, hfn⟩ (by simp [Fin.ext_iff]; omega) hq]
  have hw : wN E f = codeg E ⟨f.1, hfn1⟩ ⟨f.2, hfn⟩ := wN_eq_codeg E ⟨f.1, hfn1⟩ ⟨f.2, hfn⟩
  rw [hw]
  push_cast
  calc c f * Ci * ((codeg E ⟨f.1, hfn1⟩ ⟨f.2, hfn⟩ : ZMod p) * (((r - 2).choose (q - 2) : ℕ) : ZMod p))
      = c f * (codeg E ⟨f.1, hfn1⟩ ⟨f.2, hfn⟩ : ZMod p) *
          ((((r - 2).choose (q - 2) : ℕ) : ZMod p) * Ci) := by ring
    _ = _ := by rw [hC, mul_one]
theorem regV_gP2 [CharP F 2] {n r q ℓ : ℕ} (ι : F →+ (Fin ℓ → ZMod 2)) (hqr : q ≤ r)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E q σ) (elt : ℕ → F) (tf : Fin n → F) (c m : ℕ) (cp : ℕ × ℕ → Fin m → F)
    (hdeg : q = r ∨ MomDeg c m q) (t : Fin ℓ) :
    (((CORE.regV q (2 ^ (liftA r q + 1)) (gP2 n r q ι elt (List.ofFn tf) c m cp t) (net σ) : ℕ) :
        ZMod (2 ^ (liftA r q + 1))) = 0 ↔ ι (∑ e ∈ E, FnP n elt tf c m cp e) t = 0) := by
  classical
  have hdeg' : q = r ∨ DegLE (FnP n elt tf c m cp) q := by
    rcases hdeg with h | h
    · exact Or.inl h
    · exact Or.inr (degLE_FnP n elt tf c m q cp h)
  have hsum := ORC.lift_reg_sum hqr ι (FnP n elt tf c m cp) hdeg' E hE (net σ)
    (fun B hB => net_eq_yOf' E hE σ hσ B hB)
  have hcast : (((CORE.regV q (2 ^ (liftA r q + 1)) (gP2 n r q ι elt (List.ofFn tf) c m cp t) (net σ) : ℕ) :
        ZMod (2 ^ (liftA r q + 1)))) =
      (∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        net σ B • gLift r q ι (FnP n elt tf c m cp) B) t := by
    rw [CORE.cast_regV, Finset.sum_apply, ORC.powersetCard_univ_eq_filter, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro B _
    split_ifs with hB
    · rw [gP2, dif_pos t.2,
        gLiftL_eq r q ι _ (FnP n elt tf c m cp) _ (ORC.nodup_toFinL_canon B)
          (fun C hC => fP2_eq elt tf c m cp C ((ORC.nodup_toFinL_canon B).sublist hC)),
        ORC.toFinset_toFinL_canon]
      simp [zsmul_eq_mul]
    · simp
  rw [hcast, hsum, ← map_sum]
  exact not_iff_not.mp (encHom_ne_zero_iff (liftA r q) ι _ t)
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.MEAS HypRecov.GF PunctSketch
variable {F : Type} [Field F] [DecidableEq F]
def boxIf {m : ℕ} (c : Prop) [Decidable c] (B₁ B₂ : Box F m) : Box F m where
  Seed := B₁.Seed × B₂.Seed
  nS := if c then B₁.nS else B₂.nS
  nP := if c then B₁.nP else B₂.nP
  cS := fun p s => if c then B₁.cS p s.1 else B₂.cS p s.2
  cP := fun s => if c then B₁.cP s.1 else B₂.cP s.2
  dec := fun p s => if c then B₁.dec p s.1 else B₂.dec p s.2
instance boxIf_fintype {m : ℕ} (c : Prop) [Decidable c] (B₁ B₂ : Box F m) [Fintype B₁.Seed]
    [Fintype B₂.Seed] : Fintype (boxIf c B₁ B₂).Seed := instFintypeProd B₁.Seed B₂.Seed
instance boxIf_nonempty {m : ℕ} (c : Prop) [Decidable c] (B₁ B₂ : Box F m) [Nonempty B₁.Seed]
    [Nonempty B₂.Seed] : Nonempty (boxIf c B₁ B₂).Seed := inferInstanceAs (Nonempty (B₁.Seed × B₂.Seed))
theorem boxSpec_boxIf {m : ℕ} (c : Prop) [Decidable c] {B₁ B₂ : Box F m} [Fintype B₁.Seed]
    [Fintype B₂.Seed] {n h pmin pmax : ℕ} {β₁ β₂ : ℝ} (h₁ : c → BoxSpec B₁ n h pmin pmax β₁)
    (h₂ : ¬ c → BoxSpec B₂ n h pmin pmax β₂) :
    BoxSpec (boxIf c B₁ B₂) n h pmin pmax (if c then β₁ else β₂) := by
  intro p hp hp1 hp2 x hx
  by_cases hc : c
  · rw [if_pos hc]
    have key : ∀ s : B₁.Seed × B₂.Seed, BoxOK (boxIf c B₁ B₂) p s n h x ↔ BoxOK B₁ p s.1 n h x := by
      intro s
      simp only [BoxOK, stOf, boxIf, if_pos hc]
    have := AGM.coinProb_prod_fiber_snd (fun a (_ : B₂.Seed) => ¬ BoxOK B₁ p a n h x) β₁
      (le_trans (PR.coinProb_nonneg _) (h₁ hc p hp hp1 hp2 x hx)) (fun _ => h₁ hc p hp hp1 hp2 x hx)
    refine le_trans (le_of_eq ?_) this
    exact PR.coinProb_congr (fun s => by rw [key s])
  · rw [if_neg hc]
    have key : ∀ s : B₁.Seed × B₂.Seed, BoxOK (boxIf c B₁ B₂) p s n h x ↔ BoxOK B₂ p s.2 n h x := by
      intro s
      simp only [BoxOK, stOf, boxIf, if_neg hc]
    have := AGM.coinProb_prod_fiber_fst (fun (_ : B₁.Seed) b => ¬ BoxOK B₂ p b n h x) β₂
      (le_trans (PR.coinProb_nonneg _) (h₂ hc p hp hp1 hp2 x hx)) (fun _ => h₂ hc p hp hp1 hp2 x hx)
    refine le_trans (le_of_eq ?_) this
    exact PR.coinProb_congr (fun s => by rw [key s])
def RangeOK {m : ℕ} (B : Box F m) (n : ℕ) : Prop :=
  (∀ p s i f, f ∈ pairsF n → B.nS ≤ i → B.cS p s i f = 0) ∧
    (∀ s i f j, f ∈ pairsF n → B.nP ≤ i → B.cP s i f j = 0)
theorem rangeOK_boxIf {m : ℕ} (c : Prop) [Decidable c] {B₁ B₂ : Box F m} {n : ℕ}
    (h₁ : RangeOK B₁ n) (h₂ : RangeOK B₂ n) : RangeOK (boxIf c B₁ B₂) n := by
  constructor
  · intro p s i f hf hi
    simp only [boxIf] at hi ⊢
    split_ifs at hi ⊢
    · exact h₁.1 p s.1 i f hf hi
    · exact h₂.1 p s.2 i f hf hi
  · intro s i f j hf hi
    simp only [boxIf] at hi ⊢
    split_ifs at hi ⊢
    · exact h₁.2 s.1 i f j hf hi
    · exact h₂.2 s.2 i f j hf hi
theorem rangeOK_apBox (n m : ℕ) : RangeOK (apBox F n m) n := by
  constructor
  · intro p s i f hf hi
    simp only [apBox] at hi ⊢
    rw [if_neg]
    intro h; subst h
    obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
    unfold pIdx at hi
    nlinarith
  · intro s i f j hf hi
    simp only [apBox] at hi ⊢
    rw [if_neg]
    intro h; subst h
    obtain ⟨h1, h2⟩ := mem_pairsF.1 hf
    have hj := j.2
    unfold pIdx at hi
    have : (f.1 * n + f.2 + 1) * m ≤ n * n * m := Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith
theorem le_div_of_mul_le' {a b i : ℕ} (hb : 0 < b) (h : a * b ≤ i) : a ≤ i / b :=
  (Nat.le_div_iff_mul_le hb).2 h
theorem unR_fst_ge {n Lg Bq l LA i : ℕ} (hn : 0 < n) (hLg : 0 < Lg) (hBq : 0 < Bq)
    (hi : LA * n * Lg * Bq * (d l + 1) ≤ i) : LA ≤ (unR n Lg Bq l i).1 := by
  unfold unR
  simp only
  apply le_div_of_mul_le' hn
  apply le_div_of_mul_le' hLg
  apply le_div_of_mul_le' hBq
  apply le_div_of_mul_le' (Nat.succ_pos _)
  nlinarith
theorem rangeOK_asBox (n m h LA Lg Bq l Bz : ℕ) (hLg : 0 < Lg) (hBq : 0 < Bq) :
    RangeOK (asBox (F := F) n m h LA Lg Bq l Bz) n := by
  constructor
  · intro p s i f hf hi
    have hn : 0 < n := by have := (mem_pairsF.1 hf).2; omega
    simp only [asBox] at hi ⊢
    unfold coefS
    rw [if_neg]
    intro hc
    have := unR_fst_ge (l := l) (LA := LA) hn hLg hBq (i := i / 3) (by
      apply le_div_of_mul_le' (by norm_num); linarith)
    omega
  · intro s i f j hf hi
    have hn : 0 < n := by have := (mem_pairsF.1 hf).2; omega
    have hm : 0 < m := by have := j.2; omega
    simp only [asBox] at hi ⊢
    split_ifs with h1
    · unfold coefP
      rw [if_neg]
      intro hc
      have := unR_fst_ge (l := l) (LA := LA) hn hLg hBq (i := i / m) (by
        apply le_div_of_mul_le' hm; linarith)
      omega
    · rfl
theorem stOf_ge {m : ℕ} {B : Box F m} {n : ℕ} (hB : RangeOK B n) (p : ℕ) (s : B.Seed)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) :
    (∀ i, B.nS ≤ i → (stOf B p s n x).1 i = 0) ∧ (∀ i, B.nP ≤ i → (stOf B p s n x).2 i = 0) := by
  constructor
  · intro i hi
    simp only [stOf]
    exact Finset.sum_eq_zero (fun f hf => by rw [hB.1 p s i f hf hi, zero_mul])
  · intro i hi
    simp only [stOf]
    exact Finset.sum_eq_zero (fun f hf => Finset.sum_eq_zero (fun j _ => by
      rw [hB.2 s i f j hf hi, zero_mul]))
section Block
variable {ℓ : ℕ}
def blkMd {m : ℕ} (B : Box F m) (p M2 ℓ : ℕ) : List ℕ :=
  List.replicate B.nS p ++ List.replicate (B.nP * ℓ) M2
def blkG {m : ℕ} (B : Box F m) (p n r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (elt : ℕ → F)
    (tl : List F) (c : ℕ) (s : B.Seed) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < B.nS then gS2 p r q (fun f => B.cS p s i f) A
  else gP2 n r q ι elt tl c m (B.cP s ((i - B.nS) / ℓ)) ((i - B.nS) % ℓ) A
def stFrom {m : ℕ} (B : Box F m) (p M2 : ℕ) (ofB : (Fin ℓ → ZMod 2) → F) (vals : List ℕ) :
    BSt F p :=
  (fun i => if i < B.nS then ((vals.getD i 0 : ℕ) : ZMod p) else 0,
   fun i => if i < B.nP then
      ofB (fun t => if ((vals.getD (B.nS + i * ℓ + t) 0 : ℕ) : ZMod M2) = 0 then 0 else 1)
    else 0)
theorem zmod2_eq_one_of_ne {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl
theorem stFrom_valsOf [CharP F 2] {n m : ℕ} (B : Box F m) (hB : RangeOK B n) {p r q : ℕ}
    (hp : p.Prime) (hrp : r < p) (hq : 2 ≤ q) (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (ofB : (Fin ℓ → ZMod 2) → F) (hofB : ∀ y, ofB (ι y) = y) (elt : ℕ → F) (tf : Fin n → F)
    (c : ℕ) (s : B.Seed) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ) (hdeg : q = r ∨ MomDeg c m q)
    (x : ℕ × ℕ → ZMod p × (Fin m → F)) (hx1 : ∀ f, (x f).1 = (wN E f : ZMod p))
    (hpay : ∀ i < B.nP, ∑ e ∈ E, FnP n elt tf c m (B.cP s i) e = (stOf B p s n x).2 i) :
    stFrom B p (2 ^ (liftA r q + 1)) ofB
        (CORE.valsOf q (blkMd B p (2 ^ (liftA r q + 1)) ℓ)
          (blkG B p n r q ι elt (List.ofFn tf) c s) (net σ)) = stOf B p s n x := by
  have hge := stOf_ge hB p s x
  have hlen : (blkMd B p (2 ^ (liftA r q + 1)) ℓ).length = B.nS + B.nP * ℓ := by simp [blkMd]
  ext i
  · simp only [stFrom]
    split_ifs with hi
    · rw [CORE.getD_valsOf _ _ _ _ (by rw [hlen]; omega)]
      have hmd : (blkMd B p (2 ^ (liftA r q + 1)) ℓ).getD i 1 = p := by
        unfold blkMd
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hi)]
        simp [hi]
      rw [hmd]
      have hg : blkG B p n r q ι elt (List.ofFn tf) c s i = gS2 p r q (fun f => B.cS p s i f) := by
        funext A; simp [blkG, hi]
      rw [hg, regV_gS2 hp hrp hq hqr E hE σ hσ]
      simp only [stOf]
      exact Finset.sum_congr rfl (fun f _ => by rw [hx1])
    · exact (hge.1 i (by omega)).symm
  · simp only [stFrom]
    split_ifs with hi
    · rw [← hpay i hi, ← hofB (∑ e ∈ E, FnP n elt tf c m (B.cP s i) e)]
      congr 1
      funext t
      have hidx : B.nS + i * ℓ + t < B.nS + B.nP * ℓ := by
        have : (i + 1) * ℓ ≤ B.nP * ℓ := Nat.mul_le_mul_right _ hi
        have := t.2
        nlinarith
      rw [CORE.getD_valsOf _ _ _ _ (by rw [hlen]; exact hidx)]
      have hmd : (blkMd B p (2 ^ (liftA r q + 1)) ℓ).getD (B.nS + i * ℓ + t) 1 = 2 ^ (liftA r q + 1) := by
        unfold blkMd
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
          List.getElem?_replicate]
        simp only [List.length_replicate]
        rw [if_pos (by
          have : (i + 1) * ℓ ≤ B.nP * ℓ := Nat.mul_le_mul_right _ hi
          have := t.2
          have : B.nS + i * ℓ + ↑t - B.nS = i * ℓ + t := by omega
          rw [this]; nlinarith)]
        rfl
      rw [hmd]
      have ht : t.val < ℓ := t.2
      have hg : blkG B p n r q ι elt (List.ofFn tf) c s (B.nS + i * ℓ + t) =
          gP2 n r q ι elt (List.ofFn tf) c m (B.cP s i) t := by
        funext A
        have e1 : B.nS + i * ℓ + ↑t - B.nS = t + i * ℓ := by omega
        simp only [blkG, if_neg (show ¬ (B.nS + i * ℓ + ↑t < B.nS) by omega), e1,
          Nat.add_mul_div_right _ _ (show 0 < ℓ by omega), Nat.div_eq_of_lt ht, zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      rw [hg]
      have key := regV_gP2 ι hqr E hE σ hσ elt tf c m (B.cP s i) hdeg t
      by_cases h0 : ι (∑ e ∈ E, FnP n elt tf c m (B.cP s i) e) t = 0
      · rw [if_pos (key.2 h0), h0]
      · rw [if_neg (fun h => h0 (key.1 h)), zmod2_eq_one_of_ne h0]
    · exact (hge.2 i (by omega)).symm
end Block
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.GF HypRecov.PR HypRecov.AGM
def lvF (n k : ℕ) : ℕ := gfLevel (Nat.log 2 (256 * (n * n * k + n + 2) ^ 2) + 1)
abbrev FF (n k : ℕ) : Type := SYN.G (lvF n k)
def eltF (n k : ℕ) (i : ℕ) : FF n k := SYN.gBeta (lvF n k) i
def ZZ (n k : ℕ) : ℕ := 512 * (nSt k + 1) * (n + 1)
def c0 (k : ℕ) : ℕ := 512 * (nSt k + 1)
def Amax (n k : ℕ) : ℕ := 72 * (n * n) * (Nat.log 2 (ZZ n k) + 1) * agmL n * n
def BqP (n k : ℕ) : ℕ := 4 * Nat.clog 2 (Amax n k * c0 k)
def pminP (n k : ℕ) : ℕ := 4 * BqP n k * (d (agmLevel n) + 1) * (n * n) * Amax n k * c0 k + n * n + 1
def Wt (n k : ℕ) : ℕ := n * n * k * (n + k + 1)
def eP (n r k : ℕ) : ℕ := 20 + Nat.clog 2 (pminP n k + 1024 * Wt n k + k + r)
def PP (n r k : ℕ) : ℕ := 2 ^ (2 * eP n r k)
def BzP (n r k : ℕ) : ℕ := lenP (PP n r k)
def hS (r k s : ℕ) : ℕ := max 2 (hh r k s)
noncomputable def βs (n k : ℕ) : ℝ := 1 / (ZZ n k : ℝ) + 2 / (c0 k : ℝ)
lemma two_pow_d_lvF (n k : ℕ) : 256 * (n * n * k + n + 2) ^ 2 < 2 ^ d (lvF n k) := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (256 * (n * n * k + n + 2) ^ 2)
  have h2 : Nat.log 2 (256 * (n * n * k + n + 2) ^ 2) + 1 ≤ d (lvF n k) := le_d_gfLevel _
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
lemma sq_le_two_pow_of_ge (e : ℕ) (he : 20 ≤ e) : (2 * e + 3) * (2 * e + 3) ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith
lemma lenP_two_pow (e : ℕ) : lenP (2 ^ (2 * e)) = 2 * e + 3 := by
  unfold lenP
  have : 4 * 2 ^ (2 * e) = 2 ^ (2 * e + 2) := by rw [pow_add]; ring
  rw [this, Nat.log_pow (by norm_num)]
lemma eP_ge (n r k : ℕ) : 20 ≤ eP n r k := by unfold eP; omega
lemma eP_pow (n r k : ℕ) :
    2 ^ 20 * (pminP n k + 1024 * Wt n k + k + r) ≤ 2 ^ (eP n r k) := by
  unfold eP
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)
lemma pminP_pos (n k : ℕ) : 1 ≤ pminP n k := by unfold pminP; omega
lemma Amax_pos {n k : ℕ} (hn : 2 ≤ n) : 1 ≤ Amax n k := by
  apply Nat.pos_of_ne_zero
  simp only [Amax, agmL, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, or_false, or_self]
  omega
theorem as_beta_le {n k h : ℕ} (hn : 2 ≤ n) (h2 : 2 ≤ h) (hhn : h ≤ n) :
    1 / (ZZ n k : ℝ) + ((AS.asL h (ZZ n k) * h : ℕ) : ℝ) *
      (agmL n * (n * ((13 / 16 : ℝ) ^ BqP n k + 2 * (BqP n k * ((d (agmLevel n) + 1) *
        (2 * (n * n : ℕ) / (pminP n k : ℝ))))))) ≤ βs n k := by
  have hA : 1 ≤ Amax n k := Amax_pos hn
  have hc : 1 ≤ c0 k := by unfold c0; omega
  have hM : (AS.asL h (ZZ n k) * h) * (agmL n * n) ≤ Amax n k := by
    unfold AS.asL Amax
    have hh2 : h * h ≤ n * n := Nat.mul_le_mul hhn hhn
    calc 72 * h * (Nat.log 2 (ZZ n k) + 1) * h * (agmL n * n)
        = (72 * (Nat.log 2 (ZZ n k) + 1) * agmL n * n) * (h * h) := by ring
      _ ≤ (72 * (Nat.log 2 (ZZ n k) + 1) * agmL n * n) * (n * n) := Nat.mul_le_mul_left _ hh2
      _ = 72 * (n * n) * (Nat.log 2 (ZZ n k) + 1) * agmL n * n := by ring
  have hMR : ((AS.asL h (ZZ n k) * h : ℕ) : ℝ) * ((agmL n : ℝ) * (n : ℝ)) ≤ (Amax n k : ℝ) := by
    exact_mod_cast hM
  have hAR : (0 : ℝ) < (Amax n k : ℝ) := by exact_mod_cast hA
  have hcR : (0 : ℝ) < (c0 k : ℝ) := by exact_mod_cast hc
  have ht : (13 / 16 : ℝ) ^ BqP n k ≤ 1 / ((Amax n k : ℝ) * (c0 k : ℝ)) := by
    have hpow : Amax n k * c0 k ≤ 2 ^ Nat.clog 2 (Amax n k * c0 k) :=
      Nat.le_pow_clog (by norm_num) _
    have hpowR : (Amax n k : ℝ) * (c0 k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Amax n k * c0 k) := by
      exact_mod_cast hpow
    unfold BqP
    rw [pow_mul]
    calc ((13 / 16 : ℝ) ^ 4) ^ (Nat.clog 2 (Amax n k * c0 k))
        ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 (Amax n k * c0 k)) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 1 / (2 : ℝ) ^ (Nat.clog 2 (Amax n k * c0 k)) := by rw [one_div_pow]
      _ ≤ 1 / ((Amax n k : ℝ) * (c0 k : ℝ)) := one_div_le_one_div_of_le (by positivity) hpowR
  have hE : 2 * ((BqP n k : ℝ) * ((((d (agmLevel n) : ℕ) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) /
      (pminP n k : ℝ)))) ≤ 1 / ((Amax n k : ℝ) * (c0 k : ℝ)) := by
    have hpm : (4 * BqP n k * (d (agmLevel n) + 1) * (n * n)) * (Amax n k * c0 k) ≤ pminP n k := by
      unfold pminP
      calc (4 * BqP n k * (d (agmLevel n) + 1) * (n * n)) * (Amax n k * c0 k)
          = 4 * BqP n k * (d (agmLevel n) + 1) * (n * n) * Amax n k * c0 k := by ring
        _ ≤ 4 * BqP n k * (d (agmLevel n) + 1) * (n * n) * Amax n k * c0 k + n * n :=
          Nat.le_add_right _ _
        _ ≤ _ := Nat.le_add_right _ _
    have hpmR : (4 * (BqP n k : ℝ) * (((d (agmLevel n) : ℕ) : ℝ) + 1) * ((n * n : ℕ) : ℝ)) *
        ((Amax n k : ℝ) * (c0 k : ℝ)) ≤ (pminP n k : ℝ) := by exact_mod_cast hpm
    have hp0 : (0 : ℝ) < (pminP n k : ℝ) := by exact_mod_cast pminP_pos n k
    have heq : 2 * ((BqP n k : ℝ) * ((((d (agmLevel n) : ℕ) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) /
        (pminP n k : ℝ)))) = (4 * (BqP n k : ℝ) * (((d (agmLevel n) : ℕ) : ℝ) + 1) *
          ((n * n : ℕ) : ℝ)) / (pminP n k : ℝ) := by
      field_simp; ring
    rw [heq, div_le_div_iff₀ hp0 (by positivity)]
    linarith
  have hnn : (0 : ℝ) ≤ (13 / 16 : ℝ) ^ BqP n k + 2 * ((BqP n k : ℝ) *
      ((((d (agmLevel n) : ℕ) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) / (pminP n k : ℝ)))) := by
    positivity
  calc 1 / (ZZ n k : ℝ) + ((AS.asL h (ZZ n k) * h : ℕ) : ℝ) *
      (agmL n * (n * ((13 / 16 : ℝ) ^ BqP n k + 2 * (BqP n k * ((d (agmLevel n) + 1) *
        (2 * (n * n : ℕ) / (pminP n k : ℝ)))))))
      = 1 / (ZZ n k : ℝ) + (((AS.asL h (ZZ n k) * h : ℕ) : ℝ) * ((agmL n : ℝ) * (n : ℝ))) *
        ((13 / 16 : ℝ) ^ BqP n k + 2 * ((BqP n k : ℝ) *
          ((((d (agmLevel n) : ℕ) : ℝ) + 1) * (2 * ((n * n : ℕ) : ℝ) / (pminP n k : ℝ))))) := by
        ring
    _ ≤ 1 / (ZZ n k : ℝ) + (Amax n k : ℝ) * (1 / ((Amax n k : ℝ) * (c0 k : ℝ)) +
        1 / ((Amax n k : ℝ) * (c0 k : ℝ))) :=
        add_le_add le_rfl (mul_le_mul hMR (add_le_add ht hE) hnn hAR.le)
    _ = βs n k := by
        unfold βs
        field_simp
        ring
theorem epsPrime_le (n r k : ℕ) (hk : 1 ≤ k) : epsPrime n k (PP n r k) ≤ 1 / 256 := by
  have he20 := eP_ge n r k
  have hL := sq_le_two_pow_of_ge (eP n r k) he20
  have hX := eP_pow n r k
  have hpm := pminP_pos n k
  have h20 : 2 ^ 20 ≤ 2 ^ (eP n r k) := Nat.pow_le_pow_right (by norm_num) he20
  have h1 : 1024 * Wt n k + 256 ≤ 2 ^ (eP n r k) := by
    norm_num at hX h20
    nlinarith
  unfold epsPrime PP
  simp only [primeTrials, lenP_two_pow]
  rw [show n * n * k * (n + k + 1) = Wt n k from rfl]
  generalize eP n r k = e at *
  generalize Wt n k = W at *
  have hLR : (2 * (e : ℝ) + 3) * (2 * (e : ℝ) + 3) ≤ (2 : ℝ) ^ e := by exact_mod_cast hL
  have h1R : 1024 * (W : ℝ) + 256 ≤ (2 : ℝ) ^ e := by exact_mod_cast h1
  have hQ : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hP : ((2 ^ (2 * e) : ℕ) : ℝ) = (2 : ℝ) ^ e * (2 : ℝ) ^ e := by
    rw [two_mul, pow_add]; push_cast; ring
  rw [hP]
  push_cast
  have heq : 6 * (2 * (e : ℝ) + 3) * (2 * (e : ℝ) + 3) * ((W : ℝ) * (2 / (3 * (2 ^ e * 2 ^ e)))) +
      1 / ((2 : ℝ) ^ e * 2 ^ e) =
      (4 * ((2 * (e : ℝ) + 3) * (2 * (e : ℝ) + 3)) * (W : ℝ) + 1) / ((2 : ℝ) ^ e * 2 ^ e) := by
    field_simp; ring
  rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hW : (0 : ℝ) ≤ (W : ℝ) := by positivity
  calc (4 * ((2 * (e : ℝ) + 3) * (2 * (e : ℝ) + 3)) * (W : ℝ) + 1) * 256
      ≤ (4 * (2 : ℝ) ^ e * (W : ℝ) + 1) * 256 := by gcongr
    _ = (2 : ℝ) ^ e * (1024 * (W : ℝ)) + 256 := by ring
    _ ≤ (2 : ℝ) ^ e * (1024 * (W : ℝ)) + (2 : ℝ) ^ e * 256 := by nlinarith
    _ = (2 : ℝ) ^ e * (1024 * (W : ℝ) + 256) := by ring
    _ ≤ (2 : ℝ) ^ e * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left h1R hQ.le
    _ = 1 * ((2 : ℝ) ^ e * (2 : ℝ) ^ e) := by ring
theorem epsTag_le (n k : ℕ) (hk : 1 ≤ k) : epsTag n k (2 ^ d (lvF n k)) ≤ 1 / 256 := by
  have hX := two_pow_d_lvF n k
  have hN : 256 * (n * n * k + (n * n * k) ^ 2) ≤ 2 ^ d (lvF n k) := by
    have h4 := Nat.pow_le_pow_left (show n * n * k + 1 ≤ n * n * k + n + 2 by omega) 2
    have : n * n * k + (n * n * k) ^ 2 ≤ (n * n * k + n + 2) ^ 2 := by nlinarith
    omega
  unfold epsTag
  generalize n * n * k = N at *
  generalize d (lvF n k) = D at *
  have hNR : 256 * ((N : ℝ) + (N : ℝ) ^ 2) ≤ ((2 ^ D : ℕ) : ℝ) := by exact_mod_cast hN
  have hQ : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hQ (by norm_num)]
  linarith
theorem sum_βs_le (n k : ℕ) : ((nSt k : ℕ) : ℝ) * βs n k + βs n k ≤ 1 / 128 := by
  have h : ((nSt k : ℕ) : ℝ) * βs n k + βs n k = 1 / (512 * ((n : ℝ) + 1)) + 1 / 256 := by
    unfold βs ZZ c0
    push_cast
    field_simp
    ring
  rw [h]
  have : 1 / (512 * ((n : ℝ) + 1)) ≤ 1 / 512 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  linarith
theorem PP_facts (n r k : ℕ) :
    2 ^ 20 ≤ PP n r k ∧ pminP n k ≤ PP n r k ∧ k ≤ PP n r k ∧ r < PP n r k := by
  have he20 := eP_ge n r k
  have hX := eP_pow n r k
  have hpm := pminP_pos n k
  have h1 : 2 ^ (eP n r k) ≤ PP n r k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h20 : 2 ^ 20 ≤ 2 ^ (eP n r k) := Nat.pow_le_pow_right (by norm_num) he20
  norm_num at hX h20
  refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith⟩
theorem elt_room (n k : ℕ) : n + 2 * n * n + 1 < 2 ^ d (lvF n k) := by
  have hX := two_pow_d_lvF n k
  have h1 : n + 2 ≤ n * n * k + n + 2 := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 : n + 2 * n * n + 1 ≤ 256 * (n + 2) ^ 2 := by nlinarith
  omega
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.GF HypRecov.PR HypRecov.AGM
set_option synthInstance.maxSize 2048
abbrev asB (n r k m h : ℕ) : Box (FF n k) m :=
  asBox n m h (AS.asL h (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
def hA (n r k s : ℕ) : ℕ := if n ≤ hh r k s then 2 else hS r k s
def stBox (n r k s : ℕ) : Box (FF n k) (4 * cc s) :=
  boxIf (n ≤ hh r k s) (apBox (FF n k) n (4 * cc s)) (asB n r k (4 * cc s) (hA n r k s))
def finBox (n r k : ℕ) : Box (FF n k) 0 :=
  boxIf (n ≤ 2) (apBox (FF n k) n 0) (asB n r k 0 2)
instance hS_neZero (r k s : ℕ) : NeZero (hS r k s) := ⟨by unfold hS; omega⟩
instance hA_neZero (n r k s : ℕ) : NeZero (hA n r k s) := ⟨by unfold hA hS; split_ifs <;> omega⟩
instance stBox_fintype (n r k s : ℕ) : Fintype (stBox n r k s).Seed :=
  boxIf_fintype _ _ _
instance stBox_nonempty (n r k s : ℕ) : Nonempty (stBox n r k s).Seed :=
  boxIf_nonempty _ _ _
instance finBox_fintype (n r k : ℕ) : Fintype (finBox n r k).Seed :=
  boxIf_fintype _ _ _
instance finBox_nonempty (n r k : ℕ) : Nonempty (finBox n r k).Seed :=
  boxIf_nonempty _ _ _
theorem βs_nonneg (n k : ℕ) : 0 ≤ βs n k := by unfold βs; positivity
theorem agmL_spec (n : ℕ) : n < 2 ^ agmL n := by
  unfold agmL; exact Nat.lt_pow_succ_log_self (by norm_num) n
theorem asB_spec {n r k m h : ℕ} (hn : 2 ≤ n) (h2 : 2 ≤ h) (hhn : h ≤ n) :
    BoxSpec (asB n r k m h) n h (pminP n k) (4 * PP n r k) (βs n k) := by
  have hZ : 1 ≤ ZZ n k := by unfold ZZ; nlinarith
  have hnZ : n ≤ ZZ n k := by unfold ZZ; nlinarith
  refine boxSpec_mono (asBox_spec h2 hZ hnZ (agmL_spec n) (four_nn_le_agmLevel n)
    (lenP_spec _).le (by unfold pminP; omega) (pminP_pos n k)) le_rfl le_rfl le_rfl
    (as_beta_le hn h2 hhn)
theorem stBox_spec (n r k s : ℕ) :
    BoxSpec (stBox n r k s) n (hh r k s) (pminP n k) (4 * PP n r k) (βs n k) := by
  rw [← ite_self (c := n ≤ hh r k s) (βs n k)]
  refine boxSpec_boxIf _ (fun _ => boxSpec_mono (apBox_spec n _ _ _ _) le_rfl le_rfl le_rfl
    (βs_nonneg n k)) (fun hc => ?_)
  have h1 : 1 ≤ hh r k s := Nat.one_le_two_pow
  rw [show hA n r k s = hS r k s from if_neg hc]
  exact boxSpec_mono (asB_spec (by omega) (le_max_left _ _) (by unfold hS; omega))
    (le_max_right _ _) le_rfl le_rfl le_rfl
theorem finBox_spec (n r k : ℕ) :
    BoxSpec (finBox n r k) n 1 (pminP n k) (4 * PP n r k) (βs n k) := by
  rw [← ite_self (c := n ≤ 2) (βs n k)]
  refine boxSpec_boxIf _ (fun _ => boxSpec_mono (apBox_spec n _ _ _ _) le_rfl le_rfl le_rfl
    (βs_nonneg n k)) (fun hc => ?_)
  exact boxSpec_mono (asB_spec (by omega) le_rfl (by omega)) (by norm_num) le_rfl le_rfl le_rfl
theorem rangeOK_zero {m : ℕ} {F : Type} [Field F] [DecidableEq F] (B : Box F m) :
    RangeOK B 0 :=
  ⟨fun _ _ _ _ hf _ => absurd (mem_pairsF.1 hf) (by omega),
   fun _ _ _ _ hf _ => absurd (mem_pairsF.1 hf) (by omega)⟩
theorem BqP_pos {n k : ℕ} (hn : 1 ≤ n) : 0 < BqP n k := by
  unfold BqP
  have hA : 1 ≤ Amax n k := by
    apply Nat.pos_of_ne_zero
    simp only [Amax, agmL, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, or_false, or_self]
    omega
  have hc : 2 ≤ Amax n k * c0 k := by unfold c0; nlinarith
  have : 0 < Nat.clog 2 (Amax n k * c0 k) := Nat.clog_pos (by norm_num) hc
  omega
theorem rangeOK_asB (n r k m h : ℕ) : RangeOK (asB n r k m h) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact rangeOK_zero _
  · exact rangeOK_asBox _ _ _ _ _ _ _ _ (by unfold agmL; omega) (BqP_pos hn)
theorem rangeOK_stBox (n r k s : ℕ) : RangeOK (stBox n r k s) n :=
  rangeOK_boxIf _ (rangeOK_apBox n _) (rangeOK_asB n r k _ _)
theorem rangeOK_finBox (n r k : ℕ) : RangeOK (finBox n r k) n :=
  rangeOK_boxIf _ (rangeOK_apBox n _) (rangeOK_asB n r k _ _)
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov HypRecov.GF HypRecov.PR HypRecov.AGM
set_option synthInstance.maxSize 2048
def nSC (l Bz : ℕ) : ℕ := (d l + d l) + Bz
def parseSC (l Bz : ℕ) : List Bool → SCoin l Bz :=
  parseProd (d l + d l) (parseProd (d l) (parseBits (d l)) (parseBits (d l))) (parseBits Bz)
theorem codec_SC (l Bz : ℕ) : CodecFor (SCoin l Bz) (nSC l Bz) (parseSC l Bz) :=
  codec_prod (codec_prod (codec_bits _) (codec_bits _)) (codec_bits _)
def nAC (Lg Bq l Bz : ℕ) : ℕ := Lg * (Bq * nSC l Bz)
def parseAC (Lg Bq l Bz : ℕ) : List Bool → ACoin Lg Bq l Bz :=
  parsePiC Lg (Bq * nSC l Bz) (parsePiC Bq (nSC l Bz) (parseSC l Bz))
theorem codec_AC (Lg Bq l Bz : ℕ) : CodecFor (ACoin Lg Bq l Bz) (nAC Lg Bq l Bz) (parseAC Lg Bq l Bz) :=
  codec_piC _ _ (codec_piC _ _ (codec_SC l Bz))
def parseCol (LA n h b : ℕ) [NeZero h] (ρ : List Bool) : Fin LA → Fin n → Fin h :=
  fun a v => Fin.ofNat h (parsePiC LA (n * b) (parsePiC n b (parseFin2 b)) ρ a v).val
theorem codec_col (LA n h b : ℕ) [NeZero h] (hb : 2 ^ b = h) :
    CodecFor (Fin LA → Fin n → Fin h) (LA * (n * b)) (parseCol LA n h b) := by
  subst hb
  refine codec_congr (codec_piC LA _ (codec_piC n b (codec_fin2 b))) (fun ω => ?_)
  funext a v
  apply Fin.ext
  simp [parseCol, Fin.ofNat, Nat.mod_eq_of_lt (Fin.is_lt _)]
def nAS (n h b LA Lg Bq l Bz : ℕ) : ℕ := LA * (n * b) + LA * (h * nAC Lg Bq l Bz)
def parseAS (n h b LA Lg Bq l Bz : ℕ) [NeZero h] :
    List Bool → (Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz) :=
  parseProd (LA * (n * b)) (parseCol LA n h b)
    (parsePiC LA (h * nAC Lg Bq l Bz) (parsePiC h (nAC Lg Bq l Bz) (parseAC Lg Bq l Bz)))
theorem codec_AS (n h b LA Lg Bq l Bz : ℕ) [NeZero h] (hb : 2 ^ b = h) :
    CodecFor ((Fin LA → Fin n → Fin h) × (Fin LA → Fin h → ACoin Lg Bq l Bz))
      (nAS n h b LA Lg Bq l Bz) (parseAS n h b LA Lg Bq l Bz) :=
  codec_prod (codec_col LA n h b hb) (codec_piC _ _ (codec_piC _ _ (codec_AC Lg Bq l Bz)))
def bS (r k s : ℕ) : ℕ := max 1 (Nat.clog 2 (r * (k - 1) / 2 ^ s + 1))
theorem hS_eq (r k s : ℕ) : 2 ^ bS r k s = hS r k s := by
  unfold bS hS hh
  set c := Nat.clog 2 (r * (k - 1) / 2 ^ s + 1)
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · rw [h0]; norm_num
  · have h2 : 2 ≤ 2 ^ c := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hpos
    rw [max_eq_right hpos, max_eq_right h2]
def bA (n r k s : ℕ) : ℕ := if n ≤ hh r k s then 1 else bS r k s
theorem hA_eq (n r k s : ℕ) : 2 ^ bA n r k s = hA n r k s := by
  unfold bA hA
  split_ifs
  · norm_num
  · exact hS_eq r k s
def nStS (n r k s : ℕ) : ℕ :=
  0 + nAS n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k)
    (agmLevel n) (BzP n r k)
def parseStSeed (n r k s : ℕ) : List Bool → (stBox n r k s).Seed :=
  parseProd 0 parseUnit (parseAS n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k))
    (agmL n) (BqP n k) (agmLevel n) (BzP n r k))
theorem codec_stSeed (n r k s : ℕ) :
    CodecFor (stBox n r k s).Seed (nStS n r k s) (parseStSeed n r k s) :=
  codec_prod codec_unit (codec_AS _ _ _ _ _ _ _ _ (hA_eq n r k s))
def nFin (n r k : ℕ) : ℕ :=
  0 + nAS n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
def parseFinSeed (n r k : ℕ) : List Bool → (finBox n r k).Seed :=
  parseProd 0 parseUnit (parseAS n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
    (BzP n r k))
theorem codec_finSeed (n r k : ℕ) :
    CodecFor (finBox n r k).Seed (nFin n r k) (parseFinSeed n r k) :=
  codec_prod codec_unit (codec_AS _ _ _ _ _ _ _ _ (by norm_num))
abbrev PT (n r k : ℕ) : ℕ := primeTrials (PP n r k) (lenP (PP n r k))
abbrev PB (n r k : ℕ) : ℕ := primeBits (PP n r k)
abbrev Ωc (n r k : ℕ) : Type :=
  (Fin (PT n r k) → Fin (PB n r k) → Fin 2) × (Fin n → FF n k) ×
    ((s : Fin (nSt k)) → (stBox n r k s).Seed) × (finBox n r k).Seed
def nAll (n r k : ℕ) : ℕ :=
  PT n r k * PB n r k + (n * d (lvF n k) + ((∑ s ∈ Finset.range (nSt k), nStS n r k s) + nFin n r k))
def parseAll (n r k : ℕ) : List Bool → Ωc n r k :=
  parseProd (PT n r k * PB n r k) (parsePiC (PT n r k) (PB n r k) (parseBits (PB n r k)))
    (parseProd (n * d (lvF n k)) (parsePiC n (d (lvF n k)) (parseG (lvF n k)))
      (parseProd (∑ s ∈ Finset.range (nSt k), nStS n r k s)
        (parsePi (nSt k) (nStS n r k) (fun s => parseStSeed n r k s)) (parseFinSeed n r k)))
theorem codec_all (n r k : ℕ) : CodecFor (Ωc n r k) (nAll n r k) (parseAll n r k) :=
  codec_prod (codec_piC _ _ (codec_bits _))
    (codec_prod (codec_piC _ _ (codec_G _))
      (codec_prod (codec_pi _ _ (fun s => codec_stSeed n r k s)) (codec_finSeed n r k)))
end HypRecov.CACHE

end
section
open PunctSketch
namespace HypRecov.CACHE
open HypRecov HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.MEAS HypRecov.ALG
set_option synthInstance.maxSize 2048
abbrev M2 (r k : ℕ) : ℕ := 2 ^ (liftA r (qid r k) + 1)
def ofBF (n k : ℕ) (y : Fin (d (lvF n k)) → ZMod 2) : FF n k :=
  ⟨List.ofFn (fun t => decide (y t ≠ 0)), by simp⟩
theorem ofBF_gBits (n k : ℕ) (x : FF n k) : ofBF n k (SYN.gBits (lvF n k) x) = x := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [(ofBF n k _).2, x.2])
  intro i h1 h2
  have h3 : i < x.1.length := h2
  simp only [ofBF, List.getElem_ofFn, SYN.gBits, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    List.getD_eq_getElem _ _ h3]
  cases x.1[i] <;> simp [SYN.bitZ]
def stMd (n r k p : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => stMd n r k p j ++ blkMd (stBox n r k j) p (M2 r k) (d (lvF n k))
def stG (n r k p : ℕ) (tl : List (FF n k)) (seeds : (s : Fin (nSt k)) → (stBox n r k s).Seed) :
    ℕ → ℕ → List ℕ → ℕ
  | 0 => fun _ _ => 0
  | j + 1 => CORE.catG (stMd n r k p j).length (stG n r k p tl seeds j)
      (if h : j < nSt k then
        blkG (stBox n r k j) p n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k) tl (cc j) (seeds ⟨j, h⟩)
       else fun _ _ => 0)
def mdAll (n r k p : ℕ) : List ℕ :=
  stMd n r k p (nSt k) ++ blkMd (finBox n r k) p (M2 r k) (d (lvF n k))
def gAll (n r k p : ℕ) (x : Ωc n r k) : ℕ → List ℕ → ℕ :=
  CORE.catG (stMd n r k p (nSt k)).length (stG n r k p (List.ofFn x.2.1) x.2.2.1 (nSt k))
    (blkG (finBox n r k) p n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k) (List.ofFn x.2.1) 0
      x.2.2.2)
def decAll (n r k p : ℕ) (x : Ωc n r k) (vals : List ℕ) : Option (Iface (FF n k)) :=
  cacheDec n k (psdG (lvF n k)) cfFor (eltF n k) (stBox n r k) (finBox n r k) p (List.ofFn x.2.1)
    x.2.2.1 x.2.2.2
    (fun s => stFrom (stBox n r k s) p (M2 r k) (ofBF n k)
      ((vals.drop (stMd n r k p s).length).take
        (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length))
    (stFrom (finBox n r k) p (M2 r k) (ofBF n k) (vals.drop (stMd n r k p (nSt k)).length))
@[irreducible] def primeOf (n r k : ℕ) (ρ : List Bool) : ℕ :=
  pickPrime (PP n r k) (PB n r k) (PT n r k) (parseAll n r k ρ).1
theorem primeOf_eq (n r k : ℕ) (ρ : List Bool) :
    primeOf n r k ρ = pickPrime (PP n r k) (PB n r k) (PT n r k) (parseAll n r k ρ).1 := by
  rw [primeOf]
theorem mem_stMd {n r k p : ℕ} : ∀ {j m}, m ∈ stMd n r k p j → m = p ∨ m = M2 r k
  | 0, _, h => by simp [stMd] at h
  | j + 1, m, h => by
    simp only [stMd, blkMd, List.mem_append, List.mem_replicate] at h
    rcases h with h | h | h
    · exact mem_stMd h
    · exact Or.inl h.2
    · exact Or.inr h.2
def cacheComp' (n r k : ℕ) : CORE.CacheC n r k where
  F := FF n k
  fld := inferInstance
  deq := inferInstance
  N := nAll n r k
  md ρ := mdAll n r k (primeOf n r k ρ)
  g ρ := gAll n r k (primeOf n r k ρ) (parseAll n r k ρ)
  dec ρ vals := decAll n r k (primeOf n r k ρ) (parseAll n r k ρ) vals
  md_pos ρ m hm := by
    have hp : 0 < primeOf n r k ρ := by rw [primeOf_eq]; exact (pickPrime_prime _ _ _ _).pos
    simp only [mdAll, blkMd, List.mem_append, List.mem_replicate] at hm
    rcases hm with h | h | h
    · rcases mem_stMd h with h | h <;> subst h
      · exact hp
      · positivity
    · rw [h.2]; exact hp
    · rw [h.2]; positivity
theorem length_blkMd {F : Type} [Field F] [DecidableEq F] {m : ℕ} (B : Box F m) (p M ℓ : ℕ) :
    (blkMd B p M ℓ).length = B.nS + B.nP * ℓ := by simp [blkMd]
theorem stMd_len_le {n r k p s : ℕ} : ∀ {j}, s < j →
    (stMd n r k p s).length + (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length ≤
      (stMd n r k p j).length
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    rcases Nat.lt_or_ge s j with h' | h'
    · have := stMd_len_le (n := n) (r := r) (k := k) (p := p) h'
      simp only [stMd, List.length_append]; omega
    · have : s = j := by omega
      subst this
      simp only [stMd, List.length_append]; omega
theorem stage_slice {n r k p : ℕ} (tl : List (FF n k))
    (seeds : (s : Fin (nSt k)) → (stBox n r k s).Seed) (y : Finset (Fin n) → ℤ) (s : ℕ)
    (hs : s < nSt k) : ∀ j, s < j →
    ((CORE.valsOf (qid r k) (stMd n r k p j) (stG n r k p tl seeds j) y).drop
        (stMd n r k p s).length).take (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length =
      CORE.valsOf (qid r k) (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k)))
        (blkG (stBox n r k s) p n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k) tl (cc s)
          (seeds ⟨s, hs⟩)) y
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    have hv : CORE.valsOf (qid r k) (stMd n r k p (j + 1)) (stG n r k p tl seeds (j + 1)) y =
        CORE.valsOf (qid r k) (stMd n r k p j) (stG n r k p tl seeds j) y ++
          CORE.valsOf (qid r k) (blkMd (stBox n r k j) p (M2 r k) (d (lvF n k)))
            (if h : j < nSt k then
              blkG (stBox n r k j) p n r (qid r k) (SYN.gBits (lvF n k)) (eltF n k) tl (cc j)
                (seeds ⟨j, h⟩)
             else fun _ _ => 0) y := by
      simp only [stMd, stG]
      exact CORE.valsOf_append _ _ _ _ _ _
    rw [hv]
    rcases Nat.lt_or_ge s j with h' | h'
    · have hl := stMd_len_le (n := n) (r := r) (k := k) (p := p) h'
      rw [List.drop_append_of_le_length (by rw [CORE.length_valsOf]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, CORE.length_valsOf]; omega)]
      exact stage_slice tl seeds y s hs j h'
    · have : s = j := by omega
      subst this
      rw [List.drop_left' (CORE.length_valsOf _ _ _ _), dif_pos hs,
        List.take_of_length_le (by rw [CORE.length_valsOf])]
theorem qid_two_le {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) : 2 ≤ qid r k := by
  unfold qid
  have : 2 ≤ Nat.clog 2 k := by
    have h4 : 2 ^ 1 < k := by omega
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).2 h4
    omega
  omega
theorem nSt_eq (k : ℕ) : nSt k = Nat.clog 2 k - 1 := by
  unfold nSt Mpow; rw [Nat.log_pow (by norm_num)]
theorem momDeg_stage {r k s : ℕ} (hs : s < nSt k) :
    qid r k = r ∨ MomDeg (cc s) (4 * cc s) (qid r k) := by
  rw [nSt_eq] at hs
  unfold qid
  by_cases hq : r ≤ 1 + Nat.clog 2 k
  · left; exact min_eq_left hq
  · right
    rw [min_eq_right (by omega)]
    have hc : cc s + 1 = 2 ^ (s + 1) := by unfold cc; rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
    intro j hj
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · have := MEAS.popcount_le_of_add_two_le j (s + 1) (by rw [pow_succ]; omega)
      omega
    · have := MEAS.popcount_le_of_add_two_le (j - 2 * cc s) s (by omega)
      omega
    · have := MEAS.popcount_le_of_add_two_le (j - 3 * cc s) s (by omega)
      omega
theorem dec_eq {n r k p : ℕ} (hp : p.Prime) (hrp : r < p) (hr : 2 ≤ r) (hk : 3 ≤ k)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E (qid r k) σ) (x : Ωc n r k) :
    decAll n r k p x (CORE.valsOf (qid r k) (mdAll n r k p) (gAll n r k p x) (net σ)) =
      idealDec n k (psdG (lvF n k)) cfFor (eltF n k) (stBox n r k) (finBox n r k) E p x.2.1
        x.2.2.1 x.2.2.2 := by
  have hq := qid_two_le hr hk
  have hqr : qid r k ≤ r := min_le_left _ _
  unfold decAll idealDec mdAll gAll
  rw [CORE.valsOf_append]
  congr 1
  · funext s
    have hl := stMd_len_le (n := n) (r := r) (k := k) (p := p) (s := s) (j := nSt k) s.2
    rw [List.drop_append_of_le_length (by rw [CORE.length_valsOf]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, CORE.length_valsOf]; omega),
      stage_slice _ _ _ s s.2 _ s.2]
    exact stFrom_valsOf (stBox n r k s) (rangeOK_stBox n r k s) hp hrp hq hqr _ (ofBF n k)
      (ofBF_gBits n k) (eltF n k) x.2.1 (cc s) (x.2.2.1 s) E hE σ hσ (momDeg_stage s.2) _
      (fun _ => rfl) (fun i _ => by rw [sum_FnP]; rfl)
  · rw [List.drop_left' (CORE.length_valsOf _ _ _ _)]
    exact stFrom_valsOf (finBox n r k) (rangeOK_finBox n r k) hp hrp hq hqr _ (ofBF n k)
      (ofBF_gBits n k) (eltF n k) x.2.1 0 x.2.2.2 E hE σ hσ
      (Or.inr (fun j hj => absurd hj (Nat.not_lt_zero _))) _ (fun _ => rfl)
      (fun i _ => by simp [FnP, stOf])
def BadI (n r k : ℕ) (E : Finset (Finset (Fin n))) (x : Ωc n r k) : Prop :=
  ¬ ∃ I, idealDec n k (psdG (lvF n k)) cfFor (eltF n k) (stBox n r k) (finBox n r k) E
    (pickPrime (PP n r k) (primeBits (PP n r k)) (primeTrials (PP n r k) (lenP (PP n r k))) x.1)
    x.2.1 x.2.2.1 x.2.2.2 = some I ∧ Good n r k E I
theorem badI_le {n r k : ℕ} (hk : 3 ≤ k) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) : coinProb (BadI n r k E) ≤ 1 / 32 := by
  have hPf := PP_facts n r k
  have hmain := cache_good_abs (F := FF n k) (n := n) (r := r) hk (fun e he => (hE e he).le)
    (rootSpec_psdG (lvF n k)) (coefSpec_cfG (lvF n k)) (elt := eltF n k)
    (fun a b ha hb hab => by
      have := elt_room n k
      exact SYN.gBeta_inj (by omega) (by omega) hab)
    (B := stBox n r k) (BF := finBox n r k) (β := fun _ => βs n k) (βF := βs n k)
    (fun s => stBox_spec n r k s) (finBox_spec n r k) hPf.1 hPf.2.1 (by omega)
  refine le_trans (le_of_eq ?_) (le_trans hmain ?_)
  · rfl
  rw [card_G, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := epsPrime_le n r k (by omega)
  have h2 := epsTag_le n k (by omega)
  have h3 := sum_βs_le n k
  linarith
theorem dec_comp_eq {n r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (E : Finset (Finset (Fin n)))
    (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E (qid r k) σ)
    (ρ : List Bool) :
    (cacheComp' n r k).dec ρ (CORE.valsOf (qid r k) ((cacheComp' n r k).md ρ)
        ((cacheComp' n r k).g ρ) (net σ)) =
      idealDec n k (psdG (lvF n k)) cfFor (eltF n k) (stBox n r k) (finBox n r k) E
        (pickPrime (PP n r k) (primeBits (PP n r k)) (primeTrials (PP n r k) (lenP (PP n r k)))
          (parseAll n r k ρ).1) (parseAll n r k ρ).2.1 (parseAll n r k ρ).2.2.1
          (parseAll n r k ρ).2.2.2 := by
  have hPf := PP_facts n r k
  have hp := pickPrime_prime (PP n r k) (PB n r k) (PT n r k) (parseAll n r k ρ).1
  have hm := pickPrime_mem (PP n r k) (PB n r k) (PT n r k) (by omega) (parseAll n r k ρ).1
  have h := dec_eq (n := n) (p := primeOf n r k ρ) (by rw [primeOf_eq]; exact hp)
    (by rw [primeOf_eq]; omega) hr hk E hE σ hσ (parseAll n r k ρ)
  refine h.trans ?_
  rw [primeOf_eq]
theorem cache_spec' {n r k : ℕ} (hr : 2 ≤ r) (_hrn : r ≤ n) (hk : 3 ≤ k) :
    CORE.CacheSpec (cacheComp' n r k) (1 / 32) := by
  intro E hE σ hσ
  have hc : CodecFor (Ωc n r k) (cacheComp' n r k).N (parseAll n r k) := codec_all n r k
  have key : ∀ ω : Fin (cacheComp' n r k).N → Fin 2,
      (¬ ∃ I, (cacheComp' n r k).dec (bitsOf ω) (CORE.valsOf (qid r k)
          ((cacheComp' n r k).md (bitsOf ω)) ((cacheComp' n r k).g (bitsOf ω)) (net σ)) = some I ∧
          Good n r k E I) ↔ BadI n r k E (parseAll n r k (bitsOf ω)) := by
    intro ω
    rw [dec_comp_eq hr hk E hE σ hσ]
    rfl
  rw [coinProb_congr key, coinProb_codec hc]
  exact badI_le hk E hE
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.GF HypRecov.PR HypRecov.AGM
def coinPL (n r k : ℕ) : ℕ :=
  72 * (Nat.log 2 (ZZ n k) + 1) *
    (Nat.clog 2 (r * k + 1) + 1 + nAC (agmL n) (BqP n k) (agmLevel n) (BzP n r k))
theorem two_pow_clog_le (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 x) with h0 | hpos
  · rw [h0]; omega
  · have hx1 : 1 < x := by
      by_contra h
      have : x = 1 := by omega
      subst this; simp at hpos
    have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hx1
    have h2 : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hpos).symm
    omega
theorem hh_le (r k s : ℕ) : hh r k s ≤ 2 * (r * (k - 1) / 2 ^ s + 1) :=
  two_pow_clog_le _ (Nat.le_add_left 1 _)
theorem hA_le_two (n r k s : ℕ) : hA n r k s ≤ n + 2 := by
  unfold hA hS
  split_ifs with h
  · omega
  · have : 1 ≤ hh r k s := Nat.one_le_two_pow
    omega
theorem hA_le_hh (n r k s : ℕ) : hA n r k s ≤ hh r k s + 2 := by
  unfold hA hS; split_ifs <;> omega
theorem bA_le (n r k s : ℕ) : bA n r k s ≤ Nat.clog 2 (r * k + 1) + 1 := by
  unfold bA bS
  split_ifs
  · omega
  · have : Nat.clog 2 (r * (k - 1) / 2 ^ s + 1) ≤ Nat.clog 2 (r * k + 1) := by
      apply Nat.clog_mono_right
      have h1 : r * (k - 1) / 2 ^ s ≤ r * (k - 1) := Nat.div_le_self _ _
      have h2 : r * (k - 1) ≤ r * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    omega
theorem nStS_le (n r k s : ℕ) : nStS n r k s ≤ coinPL n r k * (n + 2) * hA n r k s := by
  have hb := bA_le n r k s
  have hh2 := hA_le_two n r k s
  unfold nStS nAS AS.asL coinPL
  set X := Nat.log 2 (ZZ n k) + 1
  set h := hA n r k s
  set b := bA n r k s
  set C := nAC (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
  set B := Nat.clog 2 (r * k + 1) + 1
  have key : n * b + h * C ≤ (n + 2) * (B + C) := by
    have e1 : n * b ≤ (n + 2) * B := Nat.mul_le_mul (by omega) hb
    have e2 : h * C ≤ (n + 2) * C := Nat.mul_le_mul_right _ hh2
    nlinarith
  calc 0 + (72 * h * X * (n * b) + 72 * h * X * (h * C)) = 72 * h * X * (n * b + h * C) := by ring
    _ ≤ 72 * h * X * ((n + 2) * (B + C)) := Nat.mul_le_mul_left _ key
    _ = 72 * X * (B + C) * (n + 2) * h := by ring
theorem nFin_le (n r k : ℕ) : nFin n r k ≤ coinPL n r k * (n + 2) * 2 := by
  unfold nFin nAS AS.asL coinPL
  set X := Nat.log 2 (ZZ n k) + 1
  set C := nAC (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
  set B := Nat.clog 2 (r * k + 1) + 1
  have key : n * 1 + 2 * C ≤ (n + 2) * (B + C) := by
    have : 1 ≤ B := by omega
    nlinarith
  calc 0 + (72 * 2 * X * (n * 1) + 72 * 2 * X * (2 * C)) = 72 * 2 * X * (n * 1 + 2 * C) := by ring
    _ ≤ 72 * 2 * X * ((n + 2) * (B + C)) := Nat.mul_le_mul_left _ key
    _ = 72 * X * (B + C) * (n + 2) * 2 := by ring
theorem sum_div_pow_le (S : ℕ) : ∀ m : ℕ, ∑ s ∈ Finset.range S, m / 2 ^ s ≤ 2 * m := by
  induction S with
  | zero => intro m; simp
  | succ S ih =>
    intro m
    rw [Finset.sum_range_succ']
    have : ∑ s ∈ Finset.range S, m / 2 ^ (s + 1) = ∑ s ∈ Finset.range S, (m / 2) / 2 ^ s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [this]
    have h1 := ih (m / 2)
    have h2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    simp only [pow_zero, Nat.div_one]
    omega
theorem sum_hA_le (n r k : ℕ) :
    ∑ s ∈ Finset.range (nSt k), hA n r k s ≤ 4 * (r * k) + 4 * nSt k := by
  calc ∑ s ∈ Finset.range (nSt k), hA n r k s
      ≤ ∑ s ∈ Finset.range (nSt k), (2 * (r * (k - 1) / 2 ^ s) + 4) :=
        Finset.sum_le_sum fun s _ => by
          have := hA_le_hh n r k s; have := hh_le r k s; omega
    _ = 2 * ∑ s ∈ Finset.range (nSt k), r * (k - 1) / 2 ^ s + 4 * nSt k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
    _ ≤ 4 * (r * k) + 4 * nSt k := by
        have h1 := sum_div_pow_le (nSt k) (r * (k - 1))
        have h2 : r * (k - 1) ≤ r * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
theorem nAll_le (n r k : ℕ) :
    (cacheComp' n r k).N ≤ 6 * BzP n r k ^ 3 + n * d (lvF n k) +
      coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k + 2) := by
  show nAll n r k ≤ _
  unfold nAll
  have hPB : PB n r k ≤ BzP n r k := by
    unfold PB primeBits BzP lenP
    have := Nat.log_mono_right (b := 2) (show 3 * PP n r k ≤ 4 * PP n r k by omega)
    omega
  have hPT : PT n r k = 6 * BzP n r k * BzP n r k := by
    simp only [PT, primeTrials, BzP]
  have h1 : PT n r k * PB n r k ≤ 6 * BzP n r k ^ 3 := by
    rw [hPT]
    calc 6 * BzP n r k * BzP n r k * PB n r k ≤ 6 * BzP n r k * BzP n r k * BzP n r k :=
          Nat.mul_le_mul_left _ hPB
      _ = 6 * BzP n r k ^ 3 := by ring
  have h2 : ∑ s ∈ Finset.range (nSt k), nStS n r k s ≤
      coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k) := by
    calc ∑ s ∈ Finset.range (nSt k), nStS n r k s
        ≤ ∑ s ∈ Finset.range (nSt k), coinPL n r k * (n + 2) * hA n r k s :=
          Finset.sum_le_sum fun s _ => nStS_le n r k s
      _ = coinPL n r k * (n + 2) * ∑ s ∈ Finset.range (nSt k), hA n r k s := by
          rw [Finset.mul_sum]
      _ ≤ coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k) :=
          Nat.mul_le_mul_left _ (sum_hA_le n r k)
  have h3 := nFin_le n r k
  have e : coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k + 2) =
      coinPL n r k * (n + 2) * (4 * (r * k) + 4 * nSt k) + coinPL n r k * (n + 2) * 2 := by ring
  rw [e]
  omega
end HypRecov.CACHE

end
section
namespace HypRecov.CORE
def cacheComp (n r k : ℕ) : CacheC n r k := CACHE.cacheComp' n r k
theorem cache_spec_stub {n r k : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) (hk : 3 ≤ k) :
    CacheSpec (cacheComp n r k) (1 / 32) :=
  CACHE.cache_spec' hr hrn hk
end HypRecov.CORE

end


