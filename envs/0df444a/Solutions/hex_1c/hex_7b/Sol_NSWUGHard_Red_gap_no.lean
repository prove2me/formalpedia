-- Prove2me | solution 1 for NSWUGHard.Red.gap_no
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:59.106934+00:00
-- url     : https://prove2.me/submissions/2585d678-dafd-46ba-87fe-d3198be3ab64

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence
import Theorems.hex_24.hex_e0.Thm_NSWUGHard_Red_small_bound
import Theorems.hex_f8.hex_45.Thm_NSWUGHard_Red_decode
import Theorems.hex_c7.hex_5b.Thm_NSWUGHard_claim_6_2

noncomputable section
open Classical

namespace NSWUGHard.SemPf

open UGInstance

theorem nodup_flatMap_key {α β : Type*} (l : List α) (f : α → List β) (key : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a ∈ l, ∀ x ∈ f a, key x = a) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine hl.pairwise_of_forall_ne ?_
  intro a ha b hb hab
  rw [Function.onFun, List.disjoint_left]
  intro x hxa hxb
  exact hab ((hk a ha x hxa).symm.trans (hk b hb x hxb))

theorem fin4_eta {α : Type*} (v : Fin 4 → α) : ![v 0, v 1, v 2, v 3] = v := by
  funext j; fin_cases j <;> rfl

theorem mem_tup4 {α : Type} (l : List α) (v : Fin 4 → α) : v ∈ tup4 l ↔ ∀ j, v j ∈ l := by
  constructor
  · intro h
    simp only [UGInstance.tup4, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a0, h0, a1, h1, a2, h2, a3, h3, rfl⟩ := h
    intro j; fin_cases j <;> simpa
  · intro h
    simp only [UGInstance.tup4, List.mem_flatMap, List.mem_map]
    exact ⟨v 0, h 0, v 1, h 1, v 2, h 2, v 3, h 3, fin4_eta v⟩

theorem nodup_tup4 {α : Type} (l : List α) (hl : l.Nodup) : (tup4 l).Nodup := by
  unfold UGInstance.tup4
  refine nodup_flatMap_key _ _ (fun v => v 0) hl ?_ ?_
  · intro a0 _
    refine nodup_flatMap_key _ _ (fun v => v 1) hl ?_ ?_
    · intro a1 _
      refine nodup_flatMap_key _ _ (fun v => v 2) hl ?_ ?_
      · intro a2 _
        refine hl.map ?_
        intro x y hxy
        have := congrFun hxy 3
        simpa using this
      · intro a2 _ x hx
        simp only [List.mem_map] at hx
        obtain ⟨a3, _, rfl⟩ := hx; rfl
    · intro a1 _ x hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a2, _, a3, _, rfl⟩ := hx; rfl
  · intro a0 _ x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a1, _, a2, _, a3, _, rfl⟩ := hx; rfl

theorem mem_cubeList (R : ℕ) (x : Fin R → Fin 3) : x ∈ cubeList R := by
  simp only [UGInstance.cubeList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨finFunctionFinEquiv x, by simp⟩

theorem nodup_cubeList (R : ℕ) : (cubeList R).Nodup :=
  (List.nodup_finRange _).map finFunctionFinEquiv.symm.injective

variable (L : UGInstance)

theorem mem_nbrList (b : Fin L.nB) (a : Fin L.nA) : a ∈ L.nbrList b ↔ (a, b) ∈ L.E := by
  simp [UGInstance.nbrList]

theorem nodup_nbrList (b : Fin L.nB) : (L.nbrList b).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_smallList (s : L.SmallGood) : s ∈ L.smallList := by
  obtain ⟨⟨b, t⟩, h⟩ := s
  simp only [UGInstance.smallList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  refine ⟨b, fun j => (t j).1, (mem_tup4 _ _).2 (fun j => (mem_nbrList L b _).2 (h j)),
    fun j => (t j).2, (mem_tup4 _ _).2 (fun j => mem_cubeList _ _), ?_⟩
  rw [dif_pos h]

theorem nodup_smallList : L.smallList.Nodup := by
  unfold UGInstance.smallList
  refine nodup_flatMap_key _ _ (fun s => s.1.1) (List.nodup_finRange _) ?_ ?_
  · intro b _
    refine nodup_flatMap_key _ _ (fun s => fun j => (s.1.2 j).1) (nodup_tup4 _ (nodup_nbrList L b))
      ?_ ?_
    · intro as _
      refine (nodup_tup4 _ (nodup_cubeList _)).filterMap ?_
      intro x y s hx hy
      by_cases h : ∀ j, (as j, b) ∈ L.E
      · rw [dif_pos h, Option.mem_def, Option.some_inj] at hx hy
        subst hx
        funext j
        have := congrArg (fun s : L.SmallGood => (s.1.2 j).2) hy
        simpa using this.symm
      · rw [dif_neg h] at hx; simp at hx
    · intro as _ s hs
      simp only [List.mem_filterMap] at hs
      obtain ⟨xs, _, hxs⟩ := hs
      by_cases h : ∀ j, (as j, b) ∈ L.E
      · rw [dif_pos h, Option.some_inj] at hxs; subst hxs; rfl
      · rw [dif_neg h] at hxs; simp at hxs
  · intro b _ s hs
    simp only [List.mem_flatMap, List.mem_filterMap] at hs
    obtain ⟨as, _, xs, _, hxs⟩ := hs
    by_cases h : ∀ j, (as j, b) ∈ L.E
    · rw [dif_pos h, Option.some_inj] at hxs; subst hxs; rfl
    · rw [dif_neg h] at hxs; simp at hxs

theorem mem_largeList (g : L.LargeGood) : g ∈ L.largeList := by
  simp [UGInstance.largeList]

theorem nodup_largeList : L.largeList.Nodup := by
  unfold UGInstance.largeList
  refine nodup_flatMap_key _ _ (fun g => g.1) (List.nodup_finRange _) ?_ ?_
  · intro a _
    exact (List.nodup_finRange _).map (fun x y h => by simpa using h)
  · intro a _ g hg
    simp only [List.mem_map] at hg
    obtain ⟨k, _, rfl⟩ := hg; rfl

theorem mem_goodList (δ : ℝ) (g : L.RGood δ) : g ∈ L.goodList δ := by
  rcases g with s | g | g
  · simp [UGInstance.goodList, (mem_smallList L) s]
  · simp [UGInstance.goodList, (mem_largeList L) g]
  · simp [UGInstance.goodList]

theorem nodup_goodList (δ : ℝ) : (L.goodList δ).Nodup := by
  unfold UGInstance.goodList
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨(nodup_smallList L).map Sum.inl_injective, (nodup_largeList L).map
    (fun x y h => by simpa using h), ?_⟩, (List.nodup_finRange _).map (fun x y h => by simpa using h), ?_⟩
  · intro a ha b hb; simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; simp
  · intro a ha b hb; simp only [List.mem_append, List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := hb
    rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

def eG (δ : ℝ) : Fin (L.goodList δ).length ≃ L.RGood δ :=
  List.Nodup.getEquivOfForallMemList _ (nodup_goodList L δ) (mem_goodList L δ)

theorem eG_apply (δ : ℝ) (g : Fin (L.goodList δ).length) : (eG L) δ g = (L.goodList δ).get g := rfl

def eN : Fin (L.nA * 3 ^ L.R) ≃ L.RAgent :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)

theorem eN_apply (i : Fin (L.nA * 3 ^ L.R)) : (eN L) i = L.agentOf i := rfl

end NSWUGHard.SemPf

noncomputable section
open Classical

namespace NSWUGHard.SemPf
open UGInstance

theorem etaPrimeRat_cast (ε : ℚ) (w : Fin 4 → Fin 3) :
    ((etaPrimeRat ε w : ℚ) : ℝ) = etaPrime (ε : ℝ) w := by
  unfold etaPrimeRat etaPrime etaRat eta mu4
  split_ifs <;> push_cast <;> ring

theorem pEpsRat_cast (R : ℕ) (ε : ℚ) (x : Fin 4 → Fin R → Fin 3) :
    ((pEpsRat R ε x : ℚ) : ℝ) = pEps R (ε : ℝ) x := by
  unfold pEpsRat pEps; push_cast [etaPrimeRat_cast]; rfl

variable (L : UGInstance)

theorem smallValueRat_cast (ε : ℚ) (s : L.SmallGood) :
    ((L.smallValueRat ε s : ℚ) : ℝ) = L.smallValue (ε : ℝ) s := by
  unfold smallValueRat smallValue; push_cast [pEpsRat_cast]; rfl

theorem redValRat_cast (ε δ lv : ℚ) (u : L.RAgent) (G : L.RGood (δ : ℝ)) :
    ((L.redValRat ε δ lv u G : ℚ) : ℝ) = L.redVal (ε : ℝ) (δ : ℝ) (lv : ℝ) u G := by
  rcases G with s | g | g
  · simp only [redValRat, redVal]; split_ifs <;> simp [smallValueRat_cast]
  · simp only [redValRat, redVal]; split_ifs <;> simp
  · simp only [redValRat, redVal]; push_cast; rfl

theorem bundle_transfer {N N' G G' : Type*} [Fintype G] [Fintype G'] (eN : N ≃ N') (eG : G ≃ G')
    (V : N' → G' → ℝ) (X : Allocation N' G') (i : N) :
    bundleValue (fun i g => V (eN i) (eG g)) (fun g => (X (eG g)).map eN.symm) i =
      bundleValue V X (eN i) := by
  unfold bundleValue
  rw [← Equiv.sum_comp eG]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : (Option.map eN.symm (X (eG g)) = some i) ↔ X (eG g) = some (eN i) := by
    cases h : X (eG g) with
    | none => simp
    | some v => simp [Equiv.symm_apply_eq]
  simp only [this]

theorem transfer_untransfer {N N' G G' : Type*} (eN : N ≃ N') (eG : G ≃ G') (Y : Allocation N G) :
    (fun g => ((fun G' => (Y (eG.symm G')).map eN) (eG g)).map eN.symm) = Y := by
  funext g
  simp only [Equiv.symm_apply_apply]
  cases Y g <;> simp

theorem cF2_realVal (ε δ : ℚ) :
    (L.cF2 ε δ).inst.realVal = fun i g =>
      L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ) ((eN L) i) ((eG L (δ : ℝ)) g) := by
  funext i g
  simp only [AddInstance.realVal, cF2, redValRat_cast]; rfl

theorem cGap_realVal (ε δ : ℚ) :
    (L.cGap ε δ).realVal = fun i g =>
      L.redVal (ε : ℝ) (δ : ℝ) (((32 / 27) / ((L.nA : ℚ) * 3 ^ L.R) : ℚ) : ℝ)
        ((eN L) i) ((eG L (δ : ℝ)) g) := by
  funext i g
  simp only [AddInstance.realVal, cGap, redValRat_cast]; rfl

end NSWUGHard.SemPf

namespace NSWUGHard.SemPf
open UGInstance

theorem sum_eta : ∑ w, eta w = 1 := by
  unfold eta
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter
      (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1)).card = 9 := by decide
  rw [this]; norm_num

theorem sum_etaPrime (ε : ℝ) : ∑ w, etaPrime ε w = 1 := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_eta, Finset.sum_const, Finset.card_univ]
  simp; ring

theorem etaPrime_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (w : Fin 4 → Fin 3) :
    0 ≤ etaPrime ε w := by
  unfold etaPrime eta mu4
  have : (0:ℝ) ≤ 1 - ε := by linarith
  split_ifs <;> positivity

theorem pEps_nonneg (R : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : Fin 4 → Fin R → Fin 3) :
    0 ≤ pEps R ε x :=
  Finset.prod_nonneg fun i _ => etaPrime_nonneg ε h0 h1 _

theorem sum_pEps (R : ℕ) (ε : ℝ) : ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x = 1 := by
  unfold pEps
  rw [← Equiv.sum_comp (Equiv.piComm (fun (_ : Fin R) (_ : Fin 4) => Fin 3))]
  have h := Finset.prod_univ_sum (fun (_ : Fin R) => (Finset.univ : Finset (Fin 4 → Fin 3)))
    (fun _ w => etaPrime ε w)
  rw [Fintype.piFinset_univ] at h
  simp only [sum_etaPrime, Finset.prod_const_one] at h
  rw [h]; rfl

variable (L : UGInstance)

theorem bireg_facts (hreg : L.IsBiregular) (hE : L.E.Nonempty) :
    0 < L.nA ∧ 0 < L.nB ∧ ∃ dB : ℕ, 0 < dB ∧ ∀ b, L.degB b = dB := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨_, ⟨dB, hdB⟩⟩ := hreg
  refine ⟨Fin.pos e.1, Fin.pos e.2, dB, ?_, hdB⟩
  rw [← hdB e.2]
  unfold degB
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩

theorem card_nbrs (b : Fin L.nB) :
    (Finset.univ.filter (fun a : Fin L.nA => (a, b) ∈ L.E)).card = L.degB b := by
  unfold degB
  refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_filter.2 ⟨ha, rfl⟩
  · intro a _ a' _ h; simpa using h
  · intro e he
    obtain ⟨he, rfl⟩ := Finset.mem_filter.1 he
    exact ⟨e.1, by simpa using he, rfl⟩

theorem smallValue_nonneg (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : L.SmallGood) :
    0 ≤ L.smallValue ε s := by
  unfold smallValue
  exact div_nonneg (pEps_nonneg _ _ h0 h1 _) (by positivity)

theorem sum_small (F : L.SmallGood → ℝ) :
    ∑ s, F s = ∑ b : Fin L.nB, ∑ as : Fin 4 → Fin L.nA, ∑ xs : Fin 4 → Fin L.R → Fin 3,
      if h : ∀ j, (as j, b) ∈ L.E then F ⟨(b, fun j => (as j, xs j)), h⟩ else 0 := by
  have h1 : ∑ s : L.SmallGood, F s = ∑ p : Fin L.nB × (Fin 4 → L.RAgent),
      if h : ∀ j, ((p.2 j).1, p.1) ∈ L.E then F ⟨p, h⟩ else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Fin L.nB × (Fin 4 → L.RAgent) =>
      ∀ j, ((p.2 j).1, p.1) ∈ L.E)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {p : Fin L.nB × (Fin 4 → L.RAgent) //
      ¬ ∀ j, ((p.2 j).1, p.1) ∈ L.E})) (fun a _ => dif_neg a.2), add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dif_pos a.2]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Fin L.nA)
    (fun _ => Fin L.R → Fin 3)).symm, Fintype.sum_prod_type]
  rfl

theorem sum_pEps_perm (R : ℕ) (ε : ℝ) (σ : Fin 4 → Equiv.Perm (Fin R)) :
    ∑ xs : Fin 4 → Fin R → Fin 3, pEps R ε (fun j => xs j ∘ ⇑(σ j)⁻¹) = 1 := by
  rw [← sum_pEps R ε]
  exact Equiv.sum_comp (Equiv.piCongrRight fun j => Equiv.arrowCongr (σ j) (Equiv.refl _))
    (pEps R ε)

theorem sum_smallValue (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε : ℝ) :
    ∑ s, L.smallValue ε s = 1 := by
  obtain ⟨hA, hB, dB, hdB, hdeg⟩ := bireg_facts L hreg hE
  rw [sum_small]
  have key : ∀ b : Fin L.nB, ∑ as : Fin 4 → Fin L.nA, ∑ xs : Fin 4 → Fin L.R → Fin 3,
      (if h : ∀ j, (as j, b) ∈ L.E then L.smallValue ε ⟨(b, fun j => (as j, xs j)), h⟩ else 0) =
      1 / L.nB := by
    intro b
    have hs : ∀ as : Fin 4 → Fin L.nA, ∑ xs : Fin 4 → Fin L.R → Fin 3,
        (if h : ∀ j, (as j, b) ∈ L.E then L.smallValue ε ⟨(b, fun j => (as j, xs j)), h⟩ else 0) =
        if (∀ j, (as j, b) ∈ L.E) then 1 / ((L.nB : ℝ) * (dB : ℝ) ^ 4) else 0 := by
      intro as
      by_cases h : ∀ j, (as j, b) ∈ L.E
      · simp only [dif_pos h, if_pos h, smallValue, hdeg]
        rw [← Finset.sum_div, sum_pEps_perm L.R ε (fun j => L.perm (as j, b))]
      · simp [h]
    simp only [hs]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun as : Fin 4 → Fin L.nA => ∀ j, (as j, b) ∈ L.E)).card =
        dB ^ 4 := by
      have : Finset.univ.filter (fun as : Fin 4 → Fin L.nA => ∀ j, (as j, b) ∈ L.E) =
          Fintype.piFinset (fun _ => Finset.univ.filter (fun a : Fin L.nA => (a, b) ∈ L.E)) := by
        ext as; simp [Fintype.mem_piFinset]
      rw [this, Fintype.card_piFinset, card_nbrs, hdeg]; simp
    rw [hc]; push_cast
    have : (0:ℝ) < dB := by exact_mod_cast hdB
    field_simp
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0:ℝ) < L.nB := by exact_mod_cast hB
  field_simp

theorem dummy_total (ε δ : ℝ) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hA : 0 < L.nA) :
    (Fintype.card (L.DummyGood δ) : ℝ) * ((1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1))) ≤ δ * (1 - ε) := by
  simp only [DummyGood, Fintype.card_fin]
  push_cast
  have hfl : (⌊δ * (L.nA : ℝ)⌋₊ : ℝ) ≤ δ * L.nA := Nat.floor_le (by positivity)
  have hApos : (0:ℝ) < L.nA := by exact_mod_cast hA
  have h3 : (0:ℝ) < 3 ^ (L.R - 1) := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have h1e : 0 ≤ 1 - ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hfl (mul_nonneg h3.le h1e)]

end NSWUGHard.SemPf

noncomputable section
open Classical

namespace NSWUGHard.SemPf
open UGInstance

variable (L : UGInstance)

def smallPart {δ : ℝ} (ε : ℝ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent) : ℝ :=
  ∑ s : L.SmallGood, (if X (Sum.inl s) = some u then L.redVal ε δ 0 u (Sum.inl s) else 0)

def largePart {δ : ℝ} (lv : ℝ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent) : ℝ :=
  ∑ lg : L.LargeGood, (if X (Sum.inr (Sum.inl lg)) = some u then (if lg.1 = u.1 then lv else 0) else 0)

def dummyPart {δ : ℝ} (ε : ℝ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent) : ℝ :=
  ∑ d : L.DummyGood δ, (if X (Sum.inr (Sum.inr d)) = some u then
    (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) else 0)

theorem bv_split {δ : ℝ} (ε lv : ℝ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent) :
    bundleValue (L.redVal ε δ lv) X u = smallPart L ε X u + largePart L lv X u + dummyPart L ε X u := by
  unfold bundleValue smallPart largePart dummyPart
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [redVal]
  rw [← add_assoc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ => by congr
    · exact Finset.sum_congr rfl fun _ _ => by congr
  · exact Finset.sum_congr rfl fun _ _ => by congr

theorem largePart_zero {δ : ℝ} (lv : ℝ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent)
    (h : ¬ L.OwnLargeRecipient X u) : largePart L lv X u = 0 := by
  unfold largePart
  refine Finset.sum_eq_zero fun lg _ => ?_
  by_cases h1 : X (Sum.inr (Sum.inl lg)) = some u
  · by_cases h2 : lg.1 = u.1
    · exfalso; apply h
      refine ⟨lg.2, ?_⟩
      have : ((u.1, lg.2) : L.LargeGood) = lg := Prod.ext h2.symm rfl
      rw [this]; exact h1
    · simp [h1, h2]
  · simp [h1]

theorem sum_owner_le {N G : Type*} [Fintype G] [DecidableEq N] (S : Finset N) (X : G → Option N) (w : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) :
    ∑ u ∈ S, ∑ g, (if X g = some u then w g else 0) ≤ ∑ g, w g := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  cases h : X g with
  | none => simp [hw g]
  | some v =>
    simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp [hw g]

theorem dummy_sum_le {δ : ℝ} (ε : ℝ) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hA : 0 < L.nA)
    (X : Allocation L.RAgent (L.RGood δ)) (S : Finset L.RAgent) :
    ∑ u ∈ S, dummyPart L ε X u ≤ δ * (1 - ε) := by
  unfold dummyPart
  have hc : (0:ℝ) ≤ (1 - ε) / ((L.nA : ℝ) * 3 ^ (L.R - 1)) := by
    apply div_nonneg (by linarith); positivity
  refine (sum_owner_le S (fun d => X (Sum.inr (Sum.inr d))) (fun _ => _) (fun _ => hc)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact dummy_total L ε δ hε1 hδ hA

theorem card_OLR_eq {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ)) :
    (((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℕ) : ℝ) =
      ∑ a, ∑ x, L.fA X a x := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  rfl

theorem cube_card (R : ℕ) : (Fintype.card (Cube 2 R) : ℝ) = 3 ^ R := by
  simp [Cube]

theorem cubeExp_bounds {R : ℕ} (f : Cube 2 R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ cubeExp (q := 2) f ∧ cubeExp (q := 2) f ≤ 1 := by
  unfold cubeExp
  have hc : (0:ℝ) < Fintype.card (Cube 2 R) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) hc.le, ?_⟩
  rw [div_le_one hc]
  calc ∑ x, f x ≤ ∑ _x : Cube 2 R, (1:ℝ) := Finset.sum_le_sum fun x _ => (hf x).2
    _ = Fintype.card (Cube 2 R) := by simp

theorem quartic_bound (t : ℝ) : (32/27) * t - 48/81 ≤ t ^ 4 := by
  have h := mul_nonneg (sq_nonneg (t - 2/3)) (add_nonneg (sq_nonneg (t + 2/3)) (by norm_num : (0:ℝ) ≤ 8/9))
  nlinarith [h]

theorem fA_bounds {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ)) (a : Fin L.nA) (x : Fin L.R → Fin 3) :
    0 ≤ L.fA X a x ∧ L.fA X a x ≤ 1 := by
  unfold fA; split_ifs <;> norm_num

theorem fB_bounds (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1)
    (b : Fin L.nB) (x : Fin L.R → Fin 3) : 0 ≤ L.fB f b x ∧ L.fB f b x ≤ 1 := by
  obtain ⟨_, _, dB, hdB, hdeg⟩ := bireg_facts L hreg hE
  unfold fB
  have hpos : (0:ℝ) < L.degB b := by rw [hdeg b]; exact_mod_cast hdB
  refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hf _ _).1) hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc (∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), f a (x ∘ ⇑(L.perm (a, b))))
      ≤ ∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), (1:ℝ) :=
        Finset.sum_le_sum fun a _ => (hf _ _).2
    _ = L.degB b := by rw [Finset.sum_const, card_nbrs]; simp

theorem core (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε τ δ : ℝ) (d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hτ : 0 < τ) (hd : 1 ≤ d) (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (hM : ∀ f : Cube 2 L.R → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ i : Fin L.R, degInfluence (q := 2) f d i ≤ τ) →
      cubeExp (q := 2) f ^ 4 - ε ≤ ∑ x : Fin 4 → Fin L.R → Fin 3, pEps L.R ε x * ∏ j : Fin 4, f (x j))
    (X : Allocation L.RAgent (L.RGood δ)) :
    ∑ u ∈ Finset.univ.filter (fun u : L.RAgent => ¬ L.OwnLargeRecipient X u), smallPart L ε X u ≤
      1 - (32/27) * (((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℝ) /
        ((L.nA : ℝ) * 3 ^ L.R)) + 48/81 + 2 * ε := by
  obtain ⟨hA, hB, _⟩ := bireg_facts L hreg hE
  have sb := NSWUGHard.Red.small_bound L hreg hE ε δ hε0 hε1 X
  set f := L.fA X with hfdef
  have hf01 : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1 := fun a x => fA_bounds L X a x
  have hdec := NSWUGHard.Red.decode L hreg ε τ d hε0 hτ hd hNo f hf01
  have hcl := NSWUGHard.claim_6_2 L hreg hE f
  set B' := L.goodNodes f d τ
  have perb : ∀ b, (32/27) * cubeExp (q := 2) (L.fB f b) - 48/81 - ε - (if b ∈ B' then 1 else 0) ≤
      ∑ x : Fin 4 → Fin L.R → Fin 3, pEps L.R ε x * ∏ j : Fin 4, L.fB f b (x j) := by
    intro b
    have hb01 := fB_bounds L hreg hE f hf01 b
    have hE01 := cubeExp_bounds (R := L.R) (L.fB f b) (fun x => hb01 x)
    have hS0 : 0 ≤ ∑ x : Fin 4 → Fin L.R → Fin 3, pEps L.R ε x * ∏ j : Fin 4, L.fB f b (x j) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (pEps_nonneg _ _ hε0.le hε1.le _)
        (Finset.prod_nonneg fun j _ => (hb01 _).1)
    have hq := quartic_bound (cubeExp (q := 2) (L.fB f b))
    by_cases hb : b ∈ B'
    · rw [if_pos hb]; nlinarith
    · rw [if_neg hb]
      have hinf : ∀ i : Fin L.R, degInfluence (q := 2) (L.fB f b) d i ≤ τ := by
        intro i; by_contra hc; push Not at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hc⟩)
      have := hM (L.fB f b) (fun x => hb01 x) hinf
      linarith
  have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => perb b)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcard : ∑ b : Fin L.nB, (if b ∈ B' then (1:ℝ) else 0) = B'.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard] at hsum
  have hEa : ∑ a, cubeExp (q := 2) (f a) =
      ((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℝ) / 3 ^ L.R := by
    unfold cubeExp
    rw [← Finset.sum_div, card_OLR_eq, cube_card]
  rw [hEa] at hcl
  have hBpos : (0:ℝ) < L.nB := by exact_mod_cast hB
  have hApos : (0:ℝ) < L.nA := by exact_mod_cast hA
  set K := ((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℝ)
  have hKb : ∑ b, cubeExp (q := 2) (L.fB f b) = L.nB * (K / ((L.nA : ℝ) * 3 ^ L.R)) := by
    rw [div_eq_iff hBpos.ne'] at hcl
    rw [hcl]; field_simp
  rw [hKb] at hsum
  set S := ∑ b : Fin L.nB, ∑ x : Fin 4 → Fin L.R → Fin 3, pEps L.R ε x * ∏ j : Fin 4, L.fB f b (x j)
  have h1 : (32/27) * (K / ((L.nA : ℝ) * 3 ^ L.R)) - 48/81 - 2 * ε ≤ S / L.nB := by
    rw [le_div_iff₀ hBpos]; nlinarith
  have h2 : ∑ u ∈ Finset.univ.filter (fun u : L.RAgent => ¬ L.OwnLargeRecipient X u),
      smallPart L ε X u ≤ 1 - S / L.nB := sb
  linarith

end NSWUGHard.SemPf

noncomputable section
open Classical

namespace NSWUGHard.SemPf
open UGInstance Family2Instance

variable (L : UGInstance)

def eNF (ε δ : ℚ) : Fin (L.cF2 ε δ).inst.n ≃ L.RAgent := eN L
def eGF (ε δ : ℚ) : Fin (L.cF2 ε δ).inst.m ≃ L.RGood (δ : ℝ) := eG L (δ : ℝ)
def eNG (ε δ : ℚ) : Fin (L.cGap ε δ).n ≃ L.RAgent := eN L
def eGG (ε δ : ℚ) : Fin (L.cGap ε δ).m ≃ L.RGood (δ : ℝ) := eG L (δ : ℝ)

def trF (ε δ : ℚ) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    Allocation (Fin (L.cF2 ε δ).inst.n) (Fin (L.cF2 ε δ).inst.m) :=
  fun g => (X (eGF L ε δ g)).map (eNF L ε δ).symm

def trG (ε δ : ℚ) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    Allocation (Fin (L.cGap ε δ).n) (Fin (L.cGap ε δ).m) :=
  fun g => (X (eGG L ε δ g)).map (eNG L ε δ).symm

theorem exists_trF (ε δ : ℚ) (Y : Allocation (Fin (L.cF2 ε δ).inst.n) (Fin (L.cF2 ε δ).inst.m)) :
    ∃ X, Y = trF L ε δ X :=
  ⟨fun G => (Y ((eGF L ε δ).symm G)).map (eNF L ε δ),
    (transfer_untransfer (eNF L ε δ) (eGF L ε δ) Y).symm⟩

theorem exists_trG (ε δ : ℚ) (Y : Allocation (Fin (L.cGap ε δ).n) (Fin (L.cGap ε δ).m)) :
    ∃ X, Y = trG L ε δ X :=
  ⟨fun G => (Y ((eGG L ε δ).symm G)).map (eNG L ε δ),
    (transfer_untransfer (eNG L ε δ) (eGG L ε δ) Y).symm⟩

theorem map_symm_eq_some {α β : Type*} (e : α ≃ β) (o : Option β) (a : α) :
    o.map e.symm = some a ↔ o = some (e a) := by
  cases o with
  | none => simp
  | some v => simp [Equiv.symm_apply_eq]

def largeOf (ε δ : ℚ) : L.RGood (δ : ℝ) → Option (Fin (L.cF2 ε δ).k)
  | Sum.inr (Sum.inl lg) => some lg.1
  | _ => none

theorem cF2_large (ε δ : ℚ) (g : Fin (L.cF2 ε δ).inst.m) :
    (L.cF2 ε δ).large g = largeOf L ε δ (eGF L ε δ g) := by
  show _ = largeOf L ε δ ((L.goodList (δ : ℝ)).get g)
  dsimp only [cF2]
  generalize (L.goodList (δ : ℝ)).get g = G
  rcases G with s | lg | dd <;> rfl

theorem cF2_val (ε δ : ℚ) (i : Fin (L.cF2 ε δ).inst.n) (g : Fin (L.cF2 ε δ).inst.m) :
    (L.cF2 ε δ).inst.val i g = L.redValRat ε δ (1 / ε) (eNF L ε δ i) (eGF L ε δ g) := rfl

theorem cF2_group (ε δ : ℚ) (i : Fin (L.cF2 ε δ).inst.n) :
    (L.cF2 ε δ).group i = (eNF L ε δ i).1 := rfl

theorem cF2_realVal' (ε δ : ℚ) :
    (L.cF2 ε δ).inst.realVal = fun i g =>
      L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ) (eNF L ε δ i) (eGF L ε δ g) := cF2_realVal L ε δ

theorem cGap_realVal' (ε δ : ℚ) :
    (L.cGap ε δ).realVal = fun i g =>
      L.redVal (ε : ℝ) (δ : ℝ) (((32 / 27) / ((L.nA : ℚ) * 3 ^ L.R) : ℚ) : ℝ)
        (eNG L ε δ i) (eGG L ε δ g) := cGap_realVal L ε δ

theorem redVal_nonneg {δ : ℝ} (ε lv : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hlv : 0 ≤ lv)
    (u : L.RAgent) (G : L.RGood δ) : 0 ≤ L.redVal ε δ lv u G := by
  rcases G with s | lg | dd
  · simp only [redVal]; split_ifs
    · exact smallValue_nonneg L ε h0 h1 s
    · exact le_rfl
  · simp only [redVal]; split_ifs
    · exact hlv
    · exact le_rfl
  · simp only [redVal]; apply div_nonneg (by linarith); positivity

theorem mem_VLR (ε δ : ℚ) (hε : ε ≠ 0) (X : Allocation L.RAgent (L.RGood (δ : ℝ)))
    (i : Fin (L.cF2 ε δ).inst.n) :
    i ∈ valuedLargeRecipients ε (L.cF2 ε δ) (trF L ε δ X) ↔ L.OwnLargeRecipient X (eNF L ε δ i) := by
  unfold valuedLargeRecipients
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, h1, h2, h3⟩
    rw [cF2_large] at h2
    rw [cF2_val] at h3
    have h1' : X (eGF L ε δ g) = some (eNF L ε δ i) := (map_symm_eq_some (eNF L ε δ) _ i).1 h1
    generalize eGF L ε δ g = G at h1' h2 h3
    rcases G with s | lg | dd
    · exact (Bool.false_ne_true h2).elim
    · simp only [redValRat] at h3
      have hl : lg.1 = (eNF L ε δ i).1 := by
        by_contra hc
        rw [if_neg hc] at h3
        exact (one_div_ne_zero hε) h3.symm
      refine ⟨lg.2, ?_⟩
      rw [show (((eNF L ε δ i).1, lg.2) : L.LargeGood) = lg from Prod.ext hl.symm rfl]
      exact h1'
    · exact (Bool.false_ne_true h2).elim
  · rintro ⟨k, hk⟩
    refine ⟨(eGF L ε δ).symm (Sum.inr (Sum.inl ((eNF L ε δ i).1, k))), ?_, ?_, ?_⟩
    · show Option.map (eNF L ε δ).symm (X (eGF L ε δ ((eGF L ε δ).symm _))) = some i
      rw [Equiv.apply_symm_apply, hk]; simp
    · rw [cF2_large, Equiv.apply_symm_apply]; rfl
    · rw [cF2_val, Equiv.apply_symm_apply]; simp [redValRat]

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : α → Prop)
    (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q (e a)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact (h a).1 ha
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨e.symm b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [h]; simpa using hb,
      by simp⟩

theorem card_VLR (ε δ : ℚ) (hε : ε ≠ 0) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    (valuedLargeRecipients ε (L.cF2 ε δ) (trF L ε δ X)).card =
      (Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card := by
  have : valuedLargeRecipients ε (L.cF2 ε δ) (trF L ε δ X) =
      Finset.univ.filter (fun i => L.OwnLargeRecipient X (eNF L ε δ i)) := by
    ext i; rw [mem_VLR L ε δ hε X i]; simp
  rw [this]
  exact card_filter_equiv (eNF L ε δ) _ _ (fun a => Iff.rfl)

theorem sum_nonVLR (ε δ : ℚ) (hε : ε ≠ 0) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    ∑ u ∈ Finset.univ.filter (fun u => u ∉ valuedLargeRecipients ε (L.cF2 ε δ) (trF L ε δ X)),
        bundleValue (L.cF2 ε δ).inst.realVal (trF L ε δ X) u =
      ∑ u ∈ Finset.univ.filter (fun u => ¬ L.OwnLargeRecipient X u),
        bundleValue (L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ)) X u := by
  rw [Finset.sum_filter, Finset.sum_filter, cF2_realVal',
    ← Equiv.sum_comp (eNF L ε δ) (fun u => if ¬ L.OwnLargeRecipient X u then
      bundleValue (L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ)) X u else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_VLR L ε δ hε X i]
  split_ifs <;> first | rfl | exact bundle_transfer (eNF L ε δ) (eGF L ε δ) _ X i

theorem usw_tr (ε δ : ℚ) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    utilitarianWelfare (L.cGap ε δ).realVal (trG L ε δ X) =
      ∑ u, bundleValue (L.redVal (ε : ℝ) (δ : ℝ)
        (((32 / 27) / ((L.nA : ℚ) * 3 ^ L.R) : ℚ) : ℝ)) X u := by
  unfold utilitarianWelfare
  rw [cGap_realVal', ← Equiv.sum_comp (eNG L ε δ)]
  exact Finset.sum_congr rfl fun i _ => bundle_transfer (eNG L ε δ) (eGG L ε δ) _ X i

def sizeR {δ : ℝ} (m : ℕ) : L.RGood δ → ℝ
  | Sum.inr (Sum.inl _) => 1
  | _ => 1 / ((m : ℝ) + 1)

theorem cGap_size (ε δ : ℚ) (g : Fin (L.cGap ε δ).m) :
    ((L.cGap ε δ).size g : ℝ) = sizeR L (L.goodList (δ : ℝ)).length (eGG L ε δ g) := by
  show _ = sizeR L (L.goodList (δ : ℝ)).length ((L.goodList (δ : ℝ)).get g)
  dsimp only [cGap]
  generalize (L.goodList (δ : ℝ)).get g = G
  rcases G with s | lg | dd <;> simp [sizeR]

theorem gapFeas_iff (ε δ : ℚ) (X : Allocation L.RAgent (L.RGood (δ : ℝ))) :
    GapFeasible (fun g => ((L.cGap ε δ).size g : ℝ)) (fun i => ((L.cGap ε δ).cap i : ℝ)) (trG L ε δ X) ↔
      ∀ u, bundleValue (fun _ G => sizeR L (L.goodList (δ : ℝ)).length G) X u ≤ 1 := by
  have key : ∀ i, (∑ g, if trG L ε δ X g = some i then ((L.cGap ε δ).size g : ℝ) else 0) =
      bundleValue (fun _ G => sizeR L (L.goodList (δ : ℝ)).length G) X (eNG L ε δ i) := by
    intro i
    rw [← bundle_transfer (eNG L ε δ) (eGG L ε δ)
      (fun _ G => sizeR L (L.goodList (δ : ℝ)).length G) X i]
    unfold bundleValue
    simp only [cGap_size]
    rfl
  have hcap : ∀ i, ((L.cGap ε δ).cap i : ℝ) = 1 := fun i => by simp [cGap]
  unfold GapFeasible
  simp only [hcap]
  constructor
  · intro h u
    have := h ((eNG L ε δ).symm u)
    rw [key, Equiv.apply_symm_apply] at this
    exact this
  · intro h i; rw [key]; exact h _

theorem pow_pred_mul_nat (hR : 0 < L.R) : 3 ^ L.R = 3 * 3 ^ (L.R - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, L.R = r + 1 := ⟨L.R - 1, by omega⟩
  rw [hr, Nat.add_sub_cancel, pow_succ]; ring

theorem pow_pred_mul (hR : 0 < L.R) : (3 : ℝ) ^ L.R = 3 * 3 ^ (L.R - 1) := by
  exact_mod_cast pow_pred_mul_nat L hR

def largeOfR {δ : ℝ} : L.RGood δ → Option (Fin L.nA)
  | Sum.inr (Sum.inl lg) => some lg.1
  | _ => none

theorem card_fst_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (j : α) :
    (Finset.univ.filter (fun p : α × β => p.1 = j)).card = Fintype.card β := by
  rw [Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem agent_group_card (j : Fin L.nA) :
    (Finset.univ.filter (fun u : L.RAgent => u.1 = j)).card = 3 ^ L.R := by
  rw [card_fst_eq]; simp

theorem large_group_card {δ : ℝ} (j : Fin L.nA) :
    (Finset.univ.filter (fun G : L.RGood δ => largeOfR L G = some j)).card = 2 * 3 ^ (L.R - 1) := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [largeOfR, reduceCtorEq, if_false, Finset.sum_const_zero, zero_add, add_zero,
    Option.some.injEq]
  rw [← Finset.card_filter, card_fst_eq]; simp

theorem group_card (ε δ : ℚ) (j : Fin (L.cF2 ε δ).k) :
    (Finset.univ.filter (fun i => (L.cF2 ε δ).group i = j)).card = 3 ^ L.R := by
  refine (card_filter_equiv (eNF L ε δ) (fun i => (L.cF2 ε δ).group i = j) (fun u => u.1 = j)
    (fun a => Iff.rfl)).trans ?_
  convert agent_group_card L j

theorem large_card (ε δ : ℚ) (j : Fin (L.cF2 ε δ).k) :
    (Finset.univ.filter (fun g => (L.cF2 ε δ).large g = some j)).card = 2 * 3 ^ (L.R - 1) := by
  refine (card_filter_equiv (eGF L ε δ) (fun g => (L.cF2 ε δ).large g = some j)
    (fun G => largeOfR L G = some j) (fun g => ?_)).trans ?_
  · rw [cF2_large]
    generalize eGF L ε δ g = G
    rcases G with s | lg | dd <;> exact Iff.rfl
  · convert large_group_card L j
    exact Iff.rfl

theorem isFamily2_cF2 (ε δ : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε)
    (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty) : IsFamily2 ε (L.cF2 ε δ) := by
  obtain ⟨hA, hB, _⟩ := bireg_facts L hreg hE
  have hε0' : (0:ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε:ℝ) < 1 := by exact_mod_cast hε1
  have hδ0' : (0:ℝ) ≤ δ := by exact_mod_cast hδ0
  have hδε' : (δ:ℝ) ≤ ε := by exact_mod_cast hδε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < L.nA * 3 ^ L.R; positivity
  · intro i g
    have : (0:ℝ) ≤ ((L.cF2 ε δ).inst.val i g : ℝ) := by
      rw [cF2_val, redValRat_cast]
      exact redVal_nonneg L _ _ hε0'.le hε1'.le (by push_cast; positivity) _ _
    exact_mod_cast this
  · intro j j'; rw [group_card, group_card]
  · intro j; rw [large_card, group_card, pow_pred_mul_nat L hR]; ring
  · intro g j u h
    rw [cF2_large] at h
    rw [cF2_val, cF2_group]
    generalize eGF L ε δ g = G at h ⊢
    rcases G with s | lg | dd
    · simp [largeOf] at h
    · have h' : lg.1 = j := Option.some.inj h
      simp only [redValRat]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (h1.symm.trans h') h2
      · exact absurd (h'.trans h2.symm) h1
      · rfl
    · simp [largeOf] at h
  · intro u
    suffices hr : ∑ g ∈ Finset.univ.filter (fun g => (L.cF2 ε δ).large g = none),
        (((L.cF2 ε δ).inst.val u g : ℚ) : ℝ) ≤ 1 + ε by exact_mod_cast hr
    rw [Finset.sum_filter]
    simp only [cF2_large, cF2_val, redValRat_cast]
    rw [Equiv.sum_comp (eGF L ε δ) (fun G => if largeOf L ε δ G = none then
      L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ) (eNF L ε δ u) G else 0)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [largeOf, reduceCtorEq, if_true, if_false, Finset.sum_const_zero, zero_add]
    have hs : ∑ s : L.SmallGood,
        L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ) (eNF L ε δ u) (Sum.inl s) ≤ 1 := by
      rw [← sum_smallValue L hreg hE (ε : ℝ)]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [redVal]; split_ifs
      · exact le_rfl
      · exact smallValue_nonneg L _ hε0'.le hε1'.le s
    have hd : ∑ dd : L.DummyGood (δ : ℝ),
        L.redVal (ε : ℝ) (δ : ℝ) ((1 / ε : ℚ) : ℝ) (eNF L ε δ u) (Sum.inr (Sum.inr dd)) ≤
          δ * (1 - ε) := by
      simp only [redVal]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact dummy_total L _ _ hε1'.le hδ0' hA
    nlinarith

end NSWUGHard.SemPf

noncomputable section
open Classical

namespace NSWUGHard.SemPf
open UGInstance Family2Instance

variable (L : UGInstance)

theorem card_OLR_struct {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ))
    (h1 : ∀ g : L.LargeGood, ∃ x, X (Sum.inr (Sum.inl g)) = some (g.1, x))
    (h2 : ∀ (u : L.RAgent) (g g' : L.LargeGood), X (Sum.inr (Sum.inl g)) = some u →
        X (Sum.inr (Sum.inl g')) = some u → g = g') :
    (Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card = L.nA * (2 * 3 ^ (L.R - 1)) := by
  have hc : (Finset.univ : Finset L.LargeGood).card = L.nA * (2 * 3 ^ (L.R - 1)) := by simp
  rw [← hc]; symm
  refine Finset.card_bij (fun lg _ => ((lg.1, Classical.choose (h1 lg)) : L.RAgent)) ?_ ?_ ?_
  · intro lg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨lg.2, Classical.choose_spec (h1 lg)⟩
  · intro a _ b _ hab
    apply h2 (a.1, Classical.choose (h1 a)) a b (Classical.choose_spec (h1 a))
    rw [hab]; exact Classical.choose_spec (h1 b)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨k, hk⟩ := hu
    refine ⟨(u.1, k), Finset.mem_univ _, ?_⟩
    have hs := hk.symm.trans (Classical.choose_spec (h1 (u.1, k)))
    exact (Option.some.inj hs).symm

theorem bv_eq {N G : Type*} [Fintype G] [DecidableEq N] (v : N → G → ℝ) (X : Allocation N G)
    (i : N) : bundleValue v X i = ∑ g, if X g = some i then v i g else 0 := by
  unfold bundleValue
  exact Finset.sum_congr rfl fun g _ => by congr

theorem sizeR_nonneg {δ : ℝ} (m : ℕ) (G : L.RGood δ) : 0 < sizeR L m G := by
  rcases G with s | lg | dd <;> simp only [sizeR] <;> positivity

theorem card_RGood (δ : ℝ) : Fintype.card (L.RGood δ) = (L.goodList δ).length := by
  rw [Fintype.card_congr (eG L δ).symm, Fintype.card_fin]

theorem feas_yes {δ : ℝ} (X : Allocation L.RAgent (L.RGood δ))
    (h1 : ∀ g : L.LargeGood, ∃ x, X (Sum.inr (Sum.inl g)) = some (g.1, x))
    (h2 : ∀ (u : L.RAgent) (g g' : L.LargeGood), X (Sum.inr (Sum.inl g)) = some u →
        X (Sum.inr (Sum.inl g')) = some u → g = g')
    (h3 : ∀ (u : L.RAgent) (g : L.RGood δ), L.OwnLargeRecipient X u → X g = some u →
        ∃ lg : L.LargeGood, g = Sum.inr (Sum.inl lg))
    (u : L.RAgent) : bundleValue (fun _ G => sizeR L (L.goodList δ).length G) X u ≤ 1 := by
  rw [bv_eq]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [sizeR]
  by_cases hu : L.OwnLargeRecipient X u
  · have hs : ∑ s : L.SmallGood, (if X (Sum.inl s) = some u then
        1 / (((L.goodList δ).length : ℝ) + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]; intro hX
      obtain ⟨lg, hlg⟩ := h3 u _ hu hX
      exact Sum.inl_ne_inr hlg
    have hd : ∑ dd : L.DummyGood δ, (if X (Sum.inr (Sum.inr dd)) = some u then
        1 / (((L.goodList δ).length : ℝ) + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun dd _ => ?_
      rw [if_neg]; intro hX
      obtain ⟨lg, hlg⟩ := h3 u _ hu hX
      simp at hlg
    rw [hs, hd, zero_add, add_zero, Finset.sum_boole]
    have : (Finset.univ.filter (fun lg : L.LargeGood => X (Sum.inr (Sum.inl lg)) = some u)).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => h2 u a b (by simpa using ha) (by simpa using hb)
    exact_mod_cast this
  · have hl : ∑ lg : L.LargeGood, (if X (Sum.inr (Sum.inl lg)) = some u then (1:ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun lg _ => ?_
      rw [if_neg]; intro hX
      apply hu
      obtain ⟨x, hx⟩ := h1 lg
      rw [hX] at hx
      have hux : u = (lg.1, x) := Option.some.inj hx
      refine ⟨lg.2, ?_⟩
      rw [show ((u.1, lg.2) : L.LargeGood) = lg from Prod.ext (by rw [hux]) rfl]
      exact hX
    rw [hl, zero_add]
    set q : ℝ := 1 / (((L.goodList δ).length : ℝ) + 1) with hq
    have hq0 : 0 ≤ q := by positivity
    have hs : ∑ s : L.SmallGood, (if X (Sum.inl s) = some u then q else 0) ≤
        Fintype.card L.SmallGood * q := by
      calc _ ≤ ∑ _s : L.SmallGood, q := Finset.sum_le_sum fun s _ => by split_ifs <;> linarith
        _ = _ := by simp
    have hd : ∑ dd : L.DummyGood δ, (if X (Sum.inr (Sum.inr dd)) = some u then q else 0) ≤
        Fintype.card (L.DummyGood δ) * q := by
      calc _ ≤ ∑ _d : L.DummyGood δ, q := Finset.sum_le_sum fun s _ => by split_ifs <;> linarith
        _ = _ := by simp
    have hcard : ((Fintype.card L.SmallGood + Fintype.card (L.DummyGood δ) : ℕ) : ℝ) ≤
        (L.goodList δ).length := by
      rw [← card_RGood L δ]
      simp only [RGood, Fintype.card_sum]
      exact_mod_cast (by omega)
    push_cast at hcard
    have hmq : ((L.goodList δ).length : ℝ) * q ≤ 1 := by
      rw [hq, mul_one_div, div_le_one (by positivity)]; linarith
    nlinarith

theorem only_large {δ : ℝ} (m : ℕ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent)
    (hf : bundleValue (fun _ G => sizeR L m G) X u ≤ 1) (lg : L.LargeGood)
    (hlg : X (Sum.inr (Sum.inl lg)) = some u) (G : L.RGood δ) (hG : X G = some u) :
    G = Sum.inr (Sum.inl lg) := by
  by_contra hne
  have hpos := sizeR_nonneg L m G
  rw [bv_eq] at hf
  beta_reduce at hf
  have := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun G => if X G = some u then sizeR L m G else 0)
    (Finset.subset_univ {Sum.inr (Sum.inl lg), G})
    (fun x _ _ => by
      show 0 ≤ (if X x = some u then sizeR L m x else 0)
      split_ifs
      · exact (sizeR_nonneg L m x).le
      · exact le_rfl)
  rw [Finset.sum_pair (Ne.symm hne)] at this
  simp only [if_pos hlg, if_pos hG] at this
  have e1 : sizeR L m (Sum.inr (Sum.inl lg) : L.RGood δ) = 1 := rfl
  rw [e1] at this
  linarith

theorem bv_OLR_gap {δ : ℝ} (ε lv : ℝ) (m : ℕ) (X : Allocation L.RAgent (L.RGood δ)) (u : L.RAgent)
    (hf : bundleValue (fun _ G => sizeR L m G) X u ≤ 1) (hu : L.OwnLargeRecipient X u) :
    bundleValue (L.redVal ε δ lv) X u = lv := by
  obtain ⟨k, hk⟩ := hu
  unfold bundleValue
  rw [Finset.sum_eq_single (Sum.inr (Sum.inl (u.1, k)))]
  · rw [if_pos hk]; simp [redVal]
  · intro G _ hG
    rw [if_neg]; intro hX; exact hG (only_large L m X u hf _ hk G hX)
  · simp

theorem gap_nonneg (ε δ : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) : (L.cGap ε δ).Nonneg := by
  refine ⟨fun i g => ?_, fun g => ?_, fun i => ?_⟩
  · have : (0:ℝ) ≤ (((L.cGap ε δ).val i g : ℚ) : ℝ) := by
      have h := congrFun (congrFun (cGap_realVal' L ε δ) i) g
      simp only [AddInstance.realVal] at h
      rw [h]
      exact redVal_nonneg L _ _ (by exact_mod_cast hε0.le) (by exact_mod_cast hε1.le)
        (by push_cast; positivity) _ _
    exact_mod_cast this
  · have : (0:ℝ) ≤ ((L.cGap ε δ).size g : ℝ) := by
      rw [cGap_size]; exact (sizeR_nonneg L _ _).le
    exact_mod_cast this
  · show (0:ℚ) ≤ 1; norm_num

theorem delta_facts (ε τ : ℚ) (d : ℕ) (hε0 : 0 < ε) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hd : 1 ≤ d) :
    0 ≤ ε * τ ^ 2 / (8 * d) ∧ ε * τ ^ 2 / (8 * d) ≤ ε := by
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
  nlinarith [mul_le_mul_of_nonneg_left h2 hε0.le]

theorem no_cast (ε τ : ℚ) (d : ℕ) (hNo : L.No ((ε * τ ^ 2 / (8 * d) : ℚ) : ℝ)) :
    L.No ((ε : ℝ) * (τ : ℝ) ^ 2 / (8 * (d : ℝ))) := by
  have e : (((ε * τ ^ 2 / (8 * d) : ℚ)) : ℝ) = (ε : ℝ) * (τ : ℝ) ^ 2 / (8 * (d : ℝ)) := by push_cast; ring
  rw [← e]; exact hNo

theorem nonOLR_split {δ : ℝ} (ε lv : ℝ) (X : Allocation L.RAgent (L.RGood δ)) :
    ∑ u ∈ Finset.univ.filter (fun u => ¬ L.OwnLargeRecipient X u), bundleValue (L.redVal ε δ lv) X u =
      ∑ u ∈ Finset.univ.filter (fun u => ¬ L.OwnLargeRecipient X u), smallPart L ε X u +
      ∑ u ∈ Finset.univ.filter (fun u => ¬ L.OwnLargeRecipient X u), dummyPart L ε X u := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [bv_split, largePart_zero L _ X u (Finset.mem_filter.1 hu).2, add_zero]

theorem gap_no_main (ε τ : ℚ) (d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hd : 1 ≤ d)
    (hM : ∀ (R : ℕ) (f : Cube 2 R → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ i : Fin R, degInfluence (q := 2) f d i ≤ (τ : ℝ)) →
      cubeExp (q := 2) f ^ 4 - (ε : ℝ) ≤
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j))
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hNo : L.No ((ε * τ ^ 2 / (8 * d) : ℚ) : ℝ)) :
    (L.cGap ε (ε * τ ^ 2 / (8 * d))).Nonneg ∧
      ∀ X : Allocation (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).n)
          (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).m),
        GapFeasible (fun g => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).size g : ℝ))
          (fun i => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).cap i : ℝ)) X →
        utilitarianWelfare (L.cGap ε (ε * τ ^ 2 / (8 * d))).realVal X ≤ 129 / 81 + 3 * ε := by
  obtain ⟨hA, hB, _⟩ := bireg_facts L hreg hE
  have hNo' := no_cast L ε τ d hNo
  obtain ⟨hδ0, hδε⟩ := delta_facts ε τ d hε0 hτ0 hτ1 hd
  generalize ε * τ ^ 2 / (8 * d) = δ at hδ0 hδε ⊢
  have hε0' : (0:ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε:ℝ) < 1 := by exact_mod_cast hε1
  have hτ0' : (0:ℝ) < τ := by exact_mod_cast hτ0
  have hδ0' : (0:ℝ) ≤ δ := by exact_mod_cast hδ0
  have hδε' : (δ:ℝ) ≤ ε := by exact_mod_cast hδε
  refine ⟨gap_nonneg L ε δ hε0 hε1, ?_⟩
  intro Y hfeas
  obtain ⟨X, rfl⟩ := exists_trG L ε δ Y
  rw [gapFeas_iff] at hfeas
  rw [usw_tr]
  set c : ℝ := (((32 / 27) / ((L.nA : ℚ) * 3 ^ L.R) : ℚ) : ℝ) with hc
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => L.OwnLargeRecipient X u),
    nonOLR_split]
  have hO : ∀ u ∈ Finset.univ.filter (fun u => L.OwnLargeRecipient X u),
      bundleValue (L.redVal (ε : ℝ) (δ : ℝ) c) X u ≤ c :=
    fun u hu => le_of_eq (bv_OLR_gap L _ _ _ X u (hfeas u) (Finset.mem_filter.1 hu).2)
  have sO := Finset.sum_le_card_nsmul _ _ _ hO
  rw [nsmul_eq_mul] at sO
  have hcore := core L hreg hE (ε : ℝ) (τ : ℝ) (δ : ℝ) d hε0' hε1' hτ0' hd hNo'
    (fun f hf hi => hM L.R f hf hi) X
  have hdum := dummy_sum_le L (ε : ℝ) hε1'.le hδ0' hA X
    (Finset.univ.filter (fun u => ¬ L.OwnLargeRecipient X u))
  have hKc : ((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℝ) * c =
      (32 / 27) * (((Finset.univ.filter (fun u => L.OwnLargeRecipient X u)).card : ℝ) /
        ((L.nA : ℝ) * 3 ^ L.R)) := by
    rw [hc]; push_cast; ring
  have hdd : (δ : ℝ) * (1 - ε) ≤ ε := by nlinarith
  linarith

end NSWUGHard.SemPf

open NSWUGHard in
theorem solution (ε τ : ℚ) (d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hd : 1 ≤ d)
    (hM : ∀ (R : ℕ) (f : Cube 2 R → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ i : Fin R, degInfluence (q := 2) f d i ≤ (τ : ℝ)) →
      cubeExp (q := 2) f ^ 4 - (ε : ℝ) ≤
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j))
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hNo : L.No ((ε * τ ^ 2 / (8 * d) : ℚ) : ℝ)) :
    (L.cGap ε (ε * τ ^ 2 / (8 * d))).Nonneg ∧
      ∀ X : Allocation (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).n)
          (Fin (L.cGap ε (ε * τ ^ 2 / (8 * d))).m),
        GapFeasible (fun g => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).size g : ℝ))
          (fun i => ((L.cGap ε (ε * τ ^ 2 / (8 * d))).cap i : ℝ)) X →
        utilitarianWelfare (L.cGap ε (ε * τ ^ 2 / (8 * d))).realVal X ≤ 129 / 81 + 3 * ε :=
  NSWUGHard.SemPf.gap_no_main ε τ d hε0 hε1 hτ0 hτ1 hd hM L hR hreg hE hNo
