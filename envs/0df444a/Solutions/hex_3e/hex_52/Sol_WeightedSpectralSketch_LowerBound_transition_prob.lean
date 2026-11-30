-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.transition_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:04.528058+00:00
-- url     : https://prove2.me/submissions/87ab5a33-51c7-4256-bb40-b017948ef9e7

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_a1.hex_97.Thm_WeightedSpectralSketch_LowerBound_reserve_good_prob
import Theorems.hex_91.hex_57.Thm_WeightedSpectralSketch_LowerBound_leave_one_out_leverage
import Theorems.hex_0b.hex_49.Thm_WeightedSpectralSketch_LowerBound_prob_slot_sym

set_option linter.unusedSectionVars false

namespace WeightedSpectralSketch.LowerBound.TRNPAux
open WeightedSpectralSketch.LowerBound Matrix
open Classical

theorem prob_eq {S : Type*} [Fintype S] (E : S → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card S := by
  unfold prob; congr

theorem prob_compl {S : Type*} [Fintype S] [Nonempty S] (P : S → Prop) :
    prob (fun x => ¬ P x) = 1 - prob P := by
  rw [prob_eq, prob_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) P
  have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [Finset.card_univ] at h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
  rw [add_comm]; exact_mod_cast h

theorem prob_mono {S : Type*} [Fintype S] {P Q : S → Prop} (h : ∀ x, P x → Q x) :
    prob P ≤ prob Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx

theorem prob_or_le {S : Type*} [Fintype S] (P Q : S → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  rw [prob_eq, prob_eq, prob_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

theorem avg_le_const {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) (c : ℝ)
    (h : ∀ x, f x ≤ c) : avg f ≤ c := by
  unfold avg
  have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc ∑ s, f s ≤ ∑ _s : S, c := Finset.sum_le_sum fun s _ => h s
    _ = c * Fintype.card S := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem lev_equiv {ι ι' m : Type*} [Fintype ι] [Fintype ι'] (g : ι' ≃ ι) (U : ι → m → ℝ)
    (v : m → ℝ) : lev (fun i' => U (g i')) v = lev U v := by
  unfold lev
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun hc => ?_
    refine iInf₂_le (fun i' => c (g i')) ?_ |>.trans ?_
    · rw [← hc]; exact Equiv.sum_comp g (fun i => c i • U i)
    · rw [Equiv.sum_comp g (fun i => c i ^ 2)]
  · refine le_iInf fun c => le_iInf fun hc => ?_
    refine iInf₂_le (fun i => c (g.symm i)) ?_ |>.trans ?_
    · rw [← hc, ← Equiv.sum_comp g.symm (fun i' => c i' • U (g i'))]; simp
    · rw [← Equiv.sum_comp g.symm (fun i' => c i' ^ 2)]

theorem rank_le_of_mem_span {m N : ℕ} {ι : Type*} [Fintype ι] (U : Fin m → Fin N → ℝ)
    (g : ι → Fin N → ℝ) (h : ∀ k, U k ∈ Submodule.span ℝ (Set.range g)) :
    (colMat U).rank ≤ Fintype.card ι := by
  rw [Matrix.rank_eq_finrank_span_cols]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range (colMat U).col))
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact h k))
    _ ≤ Fintype.card ι := finrank_range_le_card g

section
variable {ℓ t s : ℕ} [NeZero ℓ] {R : Type*} [Fintype R] {N : ℕ}
  (B : Matrix (Fin N) (EdgeSlot R) ℝ)

theorem mem_reserveSet_iff (σ : Fin ℓ × Fin (t + s + 1) ≃ R) {k : Fin ℓ} {v : R} :
    v ∈ reserveSet σ k ↔ (σ.symm v).1 = k ∧ ((σ.symm v).2 : ℕ) < t := by
  simp [reserveSet]

theorem mem_auxSet_iff (σ : Fin ℓ × Fin (t + s + 1) ≃ R) {k : Fin ℓ} {v : R} :
    v ∈ auxSet σ k ↔
      (σ.symm v).1 = k ∧ t ≤ ((σ.symm v).2 : ℕ) ∧ ((σ.symm v).2 : ℕ) < t + s := by
  simp [auxSet]

theorem card_reserve_le (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (k : Fin ℓ) :
    (reserveSet σ k).card ≤ t := by
  have : Function.Injective (fun v : reserveSet σ k =>
      (⟨((σ.symm v.1).2 : ℕ), ((mem_reserveSet_iff σ).1 v.2).2⟩ : Fin t)) := by
    intro v w hvw
    have hv := (mem_reserveSet_iff σ).1 v.2
    have hw := (mem_reserveSet_iff σ).1 w.2
    simp only [Fin.mk.injEq] at hvw
    apply Subtype.ext
    apply σ.symm.injective
    exact Prod.ext (hv.1.trans hw.1.symm) (Fin.ext hvw)
  simpa using Fintype.card_le_of_injective _ this

theorem colS_val (e : EdgeSlot R) : colS B e.1 = Bᵀ e := by
  unfold colS; rw [dif_neg e.2]

def slotFun (ℓ t s : ℕ) (i : Fin ℓ) (k : Fin s) : Fin ℓ × Fin (t + s + 1) :=
  (i, ⟨t + k.val, by have := k.isLt; omega⟩)

theorem slotFun_inj (ℓ t s : ℕ) (i : Fin ℓ) : Function.Injective (slotFun ℓ t s i) := by
  intro a b h
  have := congrArg (fun p : Fin ℓ × Fin (t + s + 1) => (p.2 : ℕ)) h
  simp only [slotFun] at this
  exact Fin.ext (by omega)

/-- The aux slots of block `i`. -/
noncomputable def auxSlots (ℓ t s : ℕ) (i : Fin ℓ) : Finset (Fin ℓ × Fin (t + s + 1)) :=
  (Finset.univ : Finset (Fin s)).map ⟨slotFun ℓ t s i, slotFun_inj ℓ t s i⟩

noncomputable def slotSet (ℓ t s : ℕ) [NeZero ℓ] (i : Fin ℓ) :
    Finset (Fin ℓ × Fin (t + s + 1)) :=
  insert (0, Fin.last (t + s)) (auxSlots ℓ t s i)

theorem mem_auxSlots {i : Fin ℓ} {p : Fin ℓ × Fin (t + s + 1)} :
    p ∈ auxSlots ℓ t s i ↔ p.1 = i ∧ t ≤ (p.2 : ℕ) ∧ (p.2 : ℕ) < t + s := by
  rw [auxSlots, Finset.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    simp only [Function.Embedding.coeFn_mk, slotFun]
    have := k.isLt
    refine ⟨trivial, ?_, ?_⟩ <;> simp <;> omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨p.2 - t, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [Function.Embedding.coeFn_mk, slotFun]
    exact Prod.ext h1.symm (Fin.ext (by simp; omega))

theorem last_not_auxSlots {i k : Fin ℓ} : (k, Fin.last (t + s)) ∉ auxSlots ℓ t s i := by
  rw [mem_auxSlots]; simp

theorem card_slotSet (i : Fin ℓ) : (slotSet ℓ t s i).card = s + 1 := by
  unfold slotSet
  rw [Finset.card_insert_of_notMem last_not_auxSlots]
  simp [auxSlots]

theorem slot_ge_t {i : Fin ℓ} {p : Fin ℓ × Fin (t + s + 1)} (hp : p ∈ slotSet ℓ t s i) :
    t ≤ (p.2 : ℕ) := by
  unfold slotSet at hp
  rcases Finset.mem_insert.1 hp with h | h
  · subst h; simp
  · exact ((mem_auxSlots).1 h).2.1

theorem perm_symm_mem {X : Type*} {S : Finset X} (τ : Equiv.Perm X)
    (hτ : ∀ x, x ∉ S → τ x = x) (p : X) : τ.symm p ∈ S ↔ p ∈ S := by
  constructor
  · intro h; by_contra hp
    rw [(Equiv.symm_apply_eq _).2 (hτ p hp).symm] at h; exact hp h
  · intro hp; by_contra hq
    have := hτ _ hq
    rw [Equiv.apply_symm_apply] at this
    exact hq (by rw [← this]; exact hp)

theorem reserveSet_trans (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (S : Finset (Fin ℓ × Fin (t + s + 1)))
    (hS : ∀ p ∈ S, t ≤ (p.2 : ℕ)) (τ : Equiv.Perm (Fin ℓ × Fin (t + s + 1)))
    (hτ : ∀ x, x ∉ S → τ x = x) (k : Fin ℓ) :
    reserveSet (τ.trans σ) k = reserveSet σ k := by
  ext v
  rw [mem_reserveSet_iff, mem_reserveSet_iff]
  simp only [Equiv.symm_trans_apply]
  set p := σ.symm v
  by_cases hp : p ∈ S
  · have hq : τ.symm p ∈ S := (perm_symm_mem τ hτ p).2 hp
    have h1 := hS _ hp; have h2 := hS _ hq
    constructor <;> intro h <;> omega
  · have : τ.symm p = p := (Equiv.symm_apply_eq _).2 (hτ p hp).symm
    rw [this]

noncomputable def RS (B : Matrix (Fin N) (EdgeSlot R) ℝ) (T : Finset R) (y v : R) (p : Prop) :
    Fin N → ℝ :=
  if p then
    ∑ e : {e : EdgeSlot R // IsReserveCol T v y e},
      (if y ∈ e.1.1 then minNormCoeff (reserveColFamily B T v y) (colS B s(v, y)) e else 0) • Bᵀ e.1
  else 0

def RG' (B : Matrix (Fin N) (EdgeSlot R) ℝ) (T : Finset R) (y v : R) : Prop :=
  v ∉ T ∧ v ≠ y ∧ lev (reserveColFamily B T v y) (colS B s(v, y)) ≤ 1

theorem RG_eq (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (k : Fin ℓ) (v : R) :
    ReserveGood B σ k v = RG' B (reserveSet σ k) (spareY σ) v := rfl

theorem rootStar_eq_RS (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (k : Fin ℓ) (v : R) :
    rootStar B σ k v = RS B (reserveSet σ k) (spareY σ) v (ReserveGood B σ k v) := rfl

theorem betaVec_congr (σ σ' : Fin ℓ × Fin (t + s + 1) ≃ R)
    (hres : ∀ k, reserveSet σ' k = reserveSet σ k) (hsp : spareY σ' = spareY σ) (i j : Fin ℓ) :
    betaVec B σ' i j = betaVec B σ i j := by
  funext v
  have hRG : ∀ k, ReserveGood B σ' k v = ReserveGood B σ k v := by
    intro k; rw [RG_eq, RG_eq, hres k, hsp]
  have hRS : ∀ k, rootStar B σ' k v = rootStar B σ k v := by
    intro k; rw [rootStar_eq_RS, rootStar_eq_RS, hRG k, hres k, hsp]
  unfold betaVec
  rw [hRG i, hRG j, hRS i, hRS j]

end

end WeightedSpectralSketch.LowerBound.TRNPAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.TRNPAux Matrix

theorem solution {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ) (ht : 0 < t)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * (t + s + 1)) {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (hB : IsIncidence B) (i j : Fin ℓ) (hij : i ≠ j) :
    1 - 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) - 4 * (t : ℝ) / (s + 1) ≤
      prob (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R => IsTransition B σ i j) := by
  have hRGi := reserve_good_prob hℓ hℓe ht hR B hB i
  have hRGj := reserve_good_prob hℓ hℓe ht hR B hB j
  obtain rfl : ‹DecidableEq R› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  haveI : Nonempty (Fin ℓ × Fin (t + s + 1) ≃ R) :=
    ⟨Fintype.equivOfCardEq (by simp [hR])⟩
  set S := slotSet ℓ t s i with hSdef
  have hs0 : ((0 : Fin ℓ), Fin.last (t + s)) ∈ S := Finset.mem_insert_self _ _
  -- the leverage event
  let Q : (Fin ℓ × Fin (t + s + 1) ≃ R) → R → Prop := fun σ v =>
    1 < lev (fun u : {u : R // u ∈ S.map σ.toEmbedding ∧ u ≠ v} => betaVec B σ i j u.1)
      (betaVec B σ i j v)
  have hhalf : (halfBlock ℓ : ℕ) ≠ 0 := by
    simp only [halfBlock, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hQ : ∀ τ : Equiv.Perm (Fin ℓ × Fin (t + s + 1)), (∀ x, x ∉ S → τ x = x) →
      ∀ σ, Q (τ.trans σ) = Q σ := by
    intro τ hτ σ
    have hmap : S.map (τ.trans σ).toEmbedding = S.map σ.toEmbedding := by
      ext v
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]
      exact perm_symm_mem τ hτ _
    have hres := reserveSet_trans σ S (fun p hp => slot_ge_t hp) τ hτ
    have hsp : spareY (τ.trans σ) = spareY σ := by
      unfold spareY
      rw [Equiv.trans_apply, hτ]
      intro hm
      rcases Finset.mem_insert.1 hm with h | h
      · have := congrArg (fun p => (p.1 : ℕ)) h; simp at this; exact hhalf (by simp [this])
      · exact last_not_auxSlots h
    have hb := betaVec_congr B σ (τ.trans σ) hres hsp i j
    funext v
    simp only [Q]
    rw [hmap, hb]
  -- each labeling: few bad vertices in σ(S)
  have hcount : ∀ σ : Fin ℓ × Fin (t + s + 1) ≃ R,
      (((S.map σ.toEmbedding).filter (Q σ)).card : ℝ) / S.card ≤ 4 * (t : ℝ) / (s + 1) := by
    intro σ
    set F := S.map σ.toEmbedding with hF
    set m := F.card with hm
    have hmS : m = s + 1 := by rw [hm, hF, Finset.card_map, hSdef, card_slotSet]
    let e : Fin m ≃ F := F.equivFin.symm
    let U : Fin m → Fin N → ℝ := fun k => betaVec B σ i j (e k).1
    -- rank bound
    let ι := ↥(reserveSet σ i ∪ reserveSet σ j)
    let g : ι → Fin N → ℝ := fun w => colS B s(spareY σ, w.1)
    have hspan : ∀ v, betaVec B σ i j v ∈ Submodule.span ℝ (Set.range g) := by
      have hroot : ∀ k, reserveSet σ k ⊆ reserveSet σ i ∪ reserveSet σ j →
          ∀ v, rootStar B σ k v ∈ Submodule.span ℝ (Set.range g) := by
        intro k hk v
        unfold rootStar
        split_ifs
        · refine Submodule.sum_mem _ fun e _ => ?_
          split_ifs with hy
          · obtain ⟨w, hw, hwT⟩ := e.2.1
            have hne : spareY σ ≠ w := by
              intro h; rw [← h, mem_reserveSet_iff] at hwT; simp [spareY] at hwT
            have he : e.1.1 = s(spareY σ, w) := (Sym2.mem_and_mem_iff hne).1 ⟨hy, hw⟩
            refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w, hk hwT⟩, ?_⟩)
            simp only [g, reserveColFamily]
            rw [← he, colS_val]
          · simp
        · exact Submodule.zero_mem _
      intro v
      unfold betaVec
      split_ifs
      · exact Submodule.sub_mem _ (hroot i Finset.subset_union_left v)
          (hroot j Finset.subset_union_right v)
      · exact Submodule.zero_mem _
    have hrank : (colMat U).rank ≤ 2 * t := by
      refine (rank_le_of_mem_span U g fun k => hspan _).trans ?_
      simp only [ι, Fintype.card_coe]
      refine (Finset.card_union_le _ _).trans ?_
      have := card_reserve_le (s := s) σ i; have := card_reserve_le (s := s) σ j; omega
    have hloo := leave_one_out_leverage U
    have hmpos : (0 : ℝ) < m := by rw [hmS]; positivity
    rw [div_le_div_iff_of_pos_right hmpos] at hloo
    -- identify the count
    have hcard : (F.filter (Q σ)).card =
        (Finset.univ.filter fun k : Fin m =>
          1 < lev (fun j' : {j' : Fin m // j' ≠ k} => U j'.1) (U k)).card := by
      symm
      refine Finset.card_bij (fun k _ => (e k).1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine Finset.mem_filter.2 ⟨(e k).2, ?_⟩
        let h : {j' : Fin m // j' ≠ k} ≃ {u : R // u ∈ F ∧ u ≠ (e k).1} :=
          { toFun := fun j' => ⟨(e j'.1).1, (e j'.1).2,
              fun hh => j'.2 (e.injective (Subtype.ext hh))⟩
            invFun := fun w => ⟨e.symm ⟨w.1, w.2.1⟩, fun hh => w.2.2 (by
              have := congrArg (fun a => (e a).1) hh; simpa using this)⟩
            left_inv := fun j' => by simp
            right_inv := fun w => by simp }
        have := lev_equiv h (fun w => betaVec B σ i j w.1) (betaVec B σ i j (e k).1)
        simp only [Q]
        rw [← this]; exact hk
      · intro a _ b _ hab; exact e.injective (Subtype.ext hab)
      · intro u hu
        have huF := (Finset.mem_filter.1 hu).1
        refine ⟨e.symm ⟨u, huF⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        let h : {j' : Fin m // j' ≠ e.symm ⟨u, huF⟩} ≃ {u' : R // u' ∈ F ∧ u' ≠ u} :=
          { toFun := fun j' => ⟨(e j'.1).1, (e j'.1).2,
              fun hh => j'.2 (by rw [Equiv.eq_symm_apply]; exact Subtype.ext hh)⟩
            invFun := fun w => ⟨e.symm ⟨w.1, w.2.1⟩, fun hh => w.2.2 (by
              have := congrArg (fun a => (e a).1) hh; simpa using this)⟩
            left_inv := fun j' => by simp
            right_inv := fun w => by simp }
        have := lev_equiv h (fun w => betaVec B σ i j w.1) (betaVec B σ i j u)
        have hQu := (Finset.mem_filter.1 hu).2
        simp only [Q] at hQu
        simp only [U, Equiv.apply_symm_apply]
        rw [← this] at hQu; exact hQu
    rw [hcard, hSdef, card_slotSet]
    have hc : (((Finset.univ.filter fun k : Fin m =>
          1 < lev (fun j' : {j' : Fin m // j' ≠ k} => U j'.1) (U k)).card : ℕ) : ℝ) ≤ 4 * t := by
      have : ((colMat U).rank : ℝ) ≤ 2 * t := by exact_mod_cast hrank
      linarith
    push_cast
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hlev : prob (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R =>
      ¬ lev (fun v : auxSet σ i => betaVec B σ i j v.1) (betaVec B σ i j (spareX σ)) ≤ 1) ≤
      4 * (t : ℝ) / (s + 1) := by
    have heq : (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R =>
        ¬ lev (fun v : auxSet σ i => betaVec B σ i j v.1) (betaVec B σ i j (spareX σ)) ≤ 1) =
        fun σ => Q σ (σ ((0 : Fin ℓ), Fin.last (t + s))) := by
      funext σ
      have hiff : ∀ u, u ∈ auxSet σ i ↔ (u ∈ S.map σ.toEmbedding ∧ u ≠ spareX σ) := by
        intro u
        rw [Finset.mem_map_equiv, mem_auxSet_iff, hSdef]
        unfold slotSet
        rw [Finset.mem_insert, mem_auxSlots]
        have hx : u = spareX σ ↔ σ.symm u = ((0 : Fin ℓ), Fin.last (t + s)) := by
          unfold spareX
          exact ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
        rw [Ne, hx]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨Or.inr ⟨h1, h2, h3⟩, fun h => ?_⟩
          rw [h] at h3; simp at h3
        · rintro ⟨h | h, hne⟩
          · exact absurd h hne
          · exact h
      have := lev_equiv (Equiv.subtypeEquivRight hiff) (fun w => betaVec B σ i j w.1)
        (betaVec B σ i j (spareX σ))
      simp only [Q, not_le]
      exact congrArg (fun z => 1 < z) this
    rw [heq, prob_slot_sym S _ hs0 Q hQ]
    exact avg_le_const _ _ fun σ => by convert hcount σ
  -- union bound
  have himp : ∀ σ : Fin ℓ × Fin (t + s + 1) ≃ R, ¬ IsTransition B σ i j →
      (¬ ReserveGood B σ i (spareX σ)) ∨ ((¬ ReserveGood B σ j (spareX σ)) ∨
        ¬ lev (fun v : auxSet σ i => betaVec B σ i j v.1) (betaVec B σ i j (spareX σ)) ≤ 1) := by
    intro σ h
    by_contra h'
    push Not at h'
    exact h ⟨hij, h'.1, h'.2.1, h'.2.2⟩
  have h1 := prob_mono himp
  have h2 := prob_or_le (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R => ¬ ReserveGood B σ i (spareX σ))
    (fun σ => (¬ ReserveGood B σ j (spareX σ)) ∨
        ¬ lev (fun v : auxSet σ i => betaVec B σ i j v.1) (betaVec B σ i j (spareX σ)) ≤ 1)
  have h3 := prob_or_le (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R => ¬ ReserveGood B σ j (spareX σ))
    (fun σ => ¬ lev (fun v : auxSet σ i => betaVec B σ i j v.1) (betaVec B σ i j (spareX σ)) ≤ 1)
  have hc := prob_compl (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R => IsTransition B σ i j)
  have h8 : 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) =
      4 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) +
        4 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) := by ring
  linarith
