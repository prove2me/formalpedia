-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_5_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:02:02.6871+00:00
-- url     : https://prove2.me/submissions/4231e8ce-8de1-4396-8513-4c888b6308b5

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

open TransvCZAlmostGood

namespace P2M_0c98fd3d

open Classical TensorProduct

section Comb

variable {V : Type} [PartialOrder V]

lemma vrank_lt_of_lt {s : Finset V} {u v : V} (hu : u ∈ s) (huv : u < v) :
    vrank s u < vrank s v := by
  unfold vrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simp [hu, huv], by simp⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans huv⟩

lemma vrank_lt_card {s : Finset V} {v : V} (hv : v ∈ s) : vrank s v < s.card := by
  unfold vrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨v, hv, by simp⟩

lemma lt_of_chain {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {u v : V} (hu : u ∈ s)
    (hv : v ∈ s) (hne : u ≠ v) (h : ¬ v < u) : u < v := by
  rcases hs hu hv hne with h' | h'
  · exact lt_of_le_of_ne h' hne
  · exact absurd (lt_of_le_of_ne h' (Ne.symm hne)) h

lemma vrank_injOn {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) :
    Set.InjOn (vrank s) (s : Set V) := by
  intro u hu v hv huv
  by_contra hne
  rcases hs hu hv hne with h | h
  · have := vrank_lt_of_lt hu (lt_of_le_of_ne h hne); omega
  · have := vrank_lt_of_lt hv (lt_of_le_of_ne h (Ne.symm hne)); omega

lemma image_vrank {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) :
    s.image (vrank s) = Finset.range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_image] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    exact Finset.mem_range.2 (vrank_lt_card hv)
  · rw [Finset.card_range, Finset.card_image_of_injOn (vrank_injOn hs)]

lemma exists_vrank {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {k : ℕ}
    (hk : k < s.card) : ∃ v ∈ s, vrank s v = k := by
  have : k ∈ s.image (vrank s) := by rw [image_vrank hs]; exact Finset.mem_range.2 hk
  simpa using this

lemma vrank_erase {s : Finset V} {v u : V} :
    vrank (s.erase v) u = vrank s u - (if v ∈ s ∧ v < u then 1 else 0) := by
  unfold vrank
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simp [h.1, h.2])]
  · rw [Finset.erase_eq_of_notMem (by simpa using h)]
    simp

lemma front_erase_low {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : vrank s v ≤ p) :
    frontFace (s.erase v) p = (frontFace s (p + 1)).erase v := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hne, hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega

lemma back_erase_low {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : vrank s v ≤ p) :
    backFace (s.erase v) p = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr with h
    · have := vrank_lt_of_lt hv h.2; omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega
  · rintro ⟨hu, hr⟩
    have hne : u ≠ v := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega

lemma front_erase_high {s : Finset V} {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : p < vrank s v) :
    frontFace (s.erase v) p = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr with h
    · have := vrank_lt_of_lt hv h.2; omega
    · omega
  · rintro ⟨hu, hr⟩
    have hne : u ≠ v := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs <;> omega

lemma back_erase_high {s : Finset V} {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : p < vrank s v) :
    backFace (s.erase v) p = (backFace s p).erase v := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hne, hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · have := vrank_lt_of_lt hv h.2; omega
    · omega

lemma front_succ_erase {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hwp : vrank s w = p + 1) :
    (frontFace s (p + 1)).erase w = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    by_contra h
    have : vrank s u = vrank s w := by omega
    exact hne (vrank_injOn hs hu hw this)
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

lemma back_erase_eq {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hwp : vrank s w = p) :
    (backFace s p).erase w = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    by_contra h
    have : vrank s u = vrank s w := by omega
    exact hne (vrank_injOn hs hu hw this)
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

/-- The combinatorial heart of the Leibniz rule. -/
lemma core {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0)
    (T : Finset V → Finset V → M) {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {p : ℕ}
    (hcard : p + 2 ≤ s.card) :
    ∑ v ∈ s, T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ w ∈ frontFace s (p + 1), T ((frontFace s (p + 1)).erase w) (backFace s (p + 1)) +
      ∑ w ∈ backFace s p, T (frontFace s p) ((backFace s p).erase w) := by
  obtain ⟨a, ha, hra⟩ := exists_vrank hs (show p < s.card by omega)
  obtain ⟨b, hb, hrb⟩ := exists_vrank hs (show p + 1 < s.card by omega)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v => vrank s v ≤ p)]
  rw [← Finset.sum_filter_add_sum_filter_not (frontFace s (p + 1)) (fun v => vrank s v ≤ p)]
  rw [← Finset.sum_filter_add_sum_filter_not (backFace s p) (fun v => vrank s v ≤ p)]
  have e1 : (frontFace s (p + 1)).filter (fun v => vrank s v ≤ p) =
      s.filter (fun v => vrank s v ≤ p) := by
    ext u; simp only [frontFace, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, h⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨hu, by omega⟩, h⟩
  have e2 : (frontFace s (p + 1)).filter (fun v => ¬ vrank s v ≤ p) = {b} := by
    ext u; simp only [frontFace, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu, h1⟩, h2⟩
      exact vrank_injOn hs hu hb (by omega)
    · rintro rfl; exact ⟨⟨hb, by omega⟩, by omega⟩
  have e3 : (backFace s p).filter (fun v => vrank s v ≤ p) = {a} := by
    ext u; simp only [backFace, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu, h1⟩, h2⟩
      exact vrank_injOn hs hu ha (by omega)
    · rintro rfl; exact ⟨⟨ha, by omega⟩, by omega⟩
  have e4 : (backFace s p).filter (fun v => ¬ vrank s v ≤ p) =
      s.filter (fun v => ¬ vrank s v ≤ p) := by
    ext u; simp only [backFace, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, h⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨hu, by omega⟩, h⟩
  rw [e1, e2, e3, e4, Finset.sum_singleton, Finset.sum_singleton,
    front_succ_erase hs hb hrb, back_erase_eq hs ha hra]
  have hX : ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T ((frontFace s (p + 1)).erase v) (backFace s (p + 1)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [front_erase_low hs hv.1 hv.2, back_erase_low hs hv.1 hv.2]
  have hY : ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace s p) ((backFace s p).erase v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [front_erase_high hv.1 (by omega), back_erase_high hv.1 (by omega)]
  rw [hX, hY]
  set X := ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T ((frontFace s (p + 1)).erase v) (backFace s (p + 1))
  set Y := ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace s p) ((backFace s p).erase v)
  set Z := T (frontFace s p) (backFace s (p + 1))
  have := h2 Z
  calc X + Y = X + Y + (Z + Z) := by rw [this, add_zero]
    _ = X + Z + (Z + Y) := by abel

end Comb

section Sheaf

variable {V : Type} [PartialOrder V] [Fintype V] {K : Type} [Field K]

lemma pmap_map {P : Type} [Preorder P] (F : PSheaf K P) {a b c : P} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (x : F.obj a) : F.map h₂ (F.map h₁ x) = F.map (h₁.trans h₂) x :=
  (LinearMap.congr_fun (F.map_comp h₁ h₂) x).symm

variable {L : OSC V}

/-- Restriction of a cochain value at the face `s` up to the simplex `τ` (zero if `s` is not a
face of `τ`). -/
noncomputable def E (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) (s : Finset V) :
    F.obj τ :=
  if h : s ∈ L.faces ∧ s ⊆ τ.1 then
    F.map (show (⟨s, h.1⟩ : L.Simp) ≤ τ from h.2) (α ⟨s, h.1⟩) else 0

lemma E_empty (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) : E F α τ ∅ = 0 := by
  unfold E
  rw [dif_neg]
  rintro ⟨h, _⟩
  exact Finset.not_nonempty_empty (L.nonempty _ h)

lemma E_of_not_face (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) {s : Finset V}
    (hs : s ∉ L.faces) : E F α τ s = 0 := by
  unfold E; rw [dif_neg]; exact fun h => hs h.1

lemma map_eq_E (F : PSheaf K L.Simp) (α : Cochain F) {σ τ : L.Simp} (h : σ ≤ τ) :
    F.map h (α σ) = E F α τ σ.1 := by
  unfold E
  rw [dif_pos ⟨σ.2, h⟩]
  rfl

lemma map_eq_E' (F : PSheaf K L.Simp) (α : Cochain F) {s : Finset V} (hs : s ∈ L.faces)
    {τ : L.Simp} (h : (⟨s, hs⟩ : L.Simp) ≤ τ) :
    F.map h (α ⟨s, hs⟩) = E F α τ s := by
  unfold E
  rw [dif_pos ⟨hs, h⟩]

lemma map_E (F : PSheaf K L.Simp) (α : Cochain F) {σ τ : L.Simp} (h : σ ≤ τ) {s : Finset V}
    (hs : s ⊆ σ.1) : F.map h (E F α σ s) = E F α τ s := by
  by_cases hf : s ∈ L.faces
  · have h1 : (⟨s, hf⟩ : L.Simp) ≤ σ := hs
    have h2 : (⟨s, hf⟩ : L.Simp) ≤ τ := hs.trans h
    rw [← map_eq_E' F α hf h1, ← map_eq_E' F α hf h2]
    exact pmap_map F h1 h _
  · rw [E_of_not_face F α σ hf, E_of_not_face F α τ hf, map_zero]

lemma frontFace_subset (s : Finset V) (p : ℕ) : frontFace s p ⊆ s := Finset.filter_subset _ _

lemma backFace_subset (s : Finset V) (p : ℕ) : backFace s p ⊆ s := Finset.filter_subset _ _

lemma simpCup_eq (F G : PSheaf K L.Simp) {σ : L.Simp} (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hc : σ.1.card = p + q + 1) :
    simpCup L p q F G α β σ = E F α σ (frontFace σ.1 p) ⊗ₜ[K] E G β σ (backFace σ.1 p) := by
  by_cases h1 : frontFace σ.1 p ∈ L.faces
  · by_cases h2 : backFace σ.1 p ∈ L.faces
    · have e : simpCup L p q F G α β σ =
          F.map (show (⟨frontFace σ.1 p, h1⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
                (α ⟨frontFace σ.1 p, h1⟩) ⊗ₜ[K]
              G.map (show (⟨backFace σ.1 p, h2⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
                (β ⟨backFace σ.1 p, h2⟩) := by
        unfold simpCup
        rw [if_pos hc, dif_pos h1]
        exact dif_pos h2
      rw [e, map_eq_E' F α h1, map_eq_E' G β h2]
    · have e : simpCup L p q F G α β σ = 0 := by
        unfold simpCup
        rw [if_pos hc, dif_pos h1]
        exact dif_neg h2
      rw [e, E_of_not_face G β σ h2, TensorProduct.tmul_zero]; rfl
  · have e : simpCup L p q F G α β σ = 0 := by
      unfold simpCup
      rw [if_pos hc]
      exact dif_neg h1
    rw [e, E_of_not_face F α σ h1, TensorProduct.zero_tmul]; rfl

lemma simpCup_zero (F G : PSheaf K L.Simp) {σ : L.Simp} (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hc : σ.1.card ≠ p + q + 1) :
    simpCup L p q F G α β σ = 0 := by
  unfold simpCup
  exact if_neg hc

lemma tensor_map_cup (F G : PSheaf K L.Simp) {σ τ : L.Simp} (h : σ ≤ τ) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) :
    (F.tensor G).map h (simpCup L p q F G α β σ) =
      if σ.1.card = p + q + 1 then E F α τ (frontFace σ.1 p) ⊗ₜ[K] E G β τ (backFace σ.1 p)
      else 0 := by
  by_cases hc : σ.1.card = p + q + 1
  · rw [simpCup_eq F G p q α β hc, if_pos hc]
    show TensorProduct.map (F.map h) (G.map h) _ = _
    rw [TensorProduct.map_tmul, map_E F α h (frontFace_subset _ _),
      map_E G β h (backFace_subset _ _)]
  · rw [simpCup_zero F G p q α β hc, if_neg hc, map_zero]; rfl

end Sheaf

section Cell

variable {K : Type} [Field K]
variable {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y]

/-- `F_{σ,c}(α σ)` if `σ ≤ c`, else `0`. -/
noncomputable def Ec (F : PSheaf K Y) (α : Cochain F) (c : Y) (σ : Y) : F.obj c :=
  if h : σ ≤ c then F.map h (α σ) else 0

/-- The value of `A^#α` at the chain `s`, pushed to the cell `c`. -/
noncomputable def Phi (A : (SD Y → K) →ₗ[K] (Y → K)) (F : PSheaf K Y) (α : Cochain F) (c : Y)
    (s : Finset Y) : F.obj c :=
  if h : s ∈ (sdOSC Y).faces then ∑ σ, Acoef A ⟨s, h⟩ σ • Ec F α c σ else 0

lemma sheafApproxCo_apply (A : (SD Y → K) →ₗ[K] (Y → K)) (F : PSheaf K Y) (α : Cochain F)
    (ρ : SD Y) :
    sheafApproxCo A F α ρ =
      ∑ σ, if h : σ ≤ carrier ρ then Acoef A ρ σ • F.map h (α σ) else 0 := by
  simp only [sheafApproxCo, LinearMap.pi_apply]
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ ≤ carrier ρ
  · erw [dif_pos h, dif_pos h]; rfl
  · erw [dif_neg h, dif_neg h]; rfl

lemma carrier_le_of_le {ρ' ρ : SD Y} (h1 : ρ' ≤ ρ) : carrier ρ' ≤ carrier ρ :=
  carrier_monotone h1

lemma sdSheaf_map (F : PSheaf K Y) {ρ' ρ : SD Y} (h1 : ρ' ≤ ρ) (x : F.obj (carrier ρ')) :
    (sdSheaf F).map h1 x = F.map (carrier_le_of_le h1) x := rfl

lemma map_approx_aux (A : (SD Y → K) →ₗ[K] (Y → K))
    (hA : ∀ (ρ : SD Y) (σ : Y), A (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ)
    (F : PSheaf K Y) (α : Cochain F) (c : Y) {ρ' ρ : SD Y} (h1 : ρ' ≤ ρ)
    (hρc : carrier ρ ≤ c) :
    F.map hρc ((sdSheaf F).map h1 (sheafApproxCo A F α ρ')) =
      ∑ σ, Acoef A ρ' σ • Ec F α c σ := by
  erw [sdSheaf_map, pmap_map, sheafApproxCo_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ≤ carrier ρ'
  · rw [dif_pos hσ, map_smul, pmap_map]
    unfold Ec
    rw [dif_pos (hσ.trans ((carrier_le_of_le h1).trans hρc))]
  · rw [dif_neg hσ, map_zero]
    have : Acoef A ρ' σ = 0 := by
      by_contra h0
      exact hσ (hA _ _ h0).1
    rw [this, zero_smul]

lemma sheafSubdivCo_apply (F : PSheaf K Y) (γ : Cochain (sdSheaf F)) (c : Y) :
    sheafSubdivCo F γ c =
      ∑ ρ : SD Y, if h : carrier ρ = c ∧ dim ρ = dim c then F.map (le_of_eq h.1) (γ ρ)
        else 0 := by
  simp only [sheafSubdivCo, LinearMap.pi_apply]
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : carrier ρ = c ∧ dim ρ = dim c
  · erw [dif_pos h, dif_pos h]; rfl
  · erw [dif_neg h, dif_neg h]; rfl

lemma map_E_approx (A : (SD Y → K) →ₗ[K] (Y → K))
    (hA : ∀ (ρ : SD Y) (σ : Y), A (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ)
    (F : PSheaf K Y) (α : Cochain F) (c : Y) {ρ : SD Y} (hρc : carrier ρ ≤ c)
    {s : Finset Y} (hs : s ⊆ ρ.1) :
    F.map hρc (E (sdSheaf F) (sheafApproxCo A F α) ρ s) = Phi A F α c s := by
  by_cases hf : s ∈ (sdOSC Y).faces
  · have h1 : (⟨s, hf⟩ : SD Y) ≤ ρ := hs
    rw [← map_eq_E' (sdSheaf F) (sheafApproxCo A F α) hf h1]
    unfold Phi
    rw [dif_pos hf]
    exact map_approx_aux A hA F α c h1 hρc
  · rw [E_of_not_face _ _ _ hf]
    unfold Phi
    rw [dif_neg hf]
    exact map_zero _

lemma cellCup_normal (A : (SD Y → K) →ₗ[K] (Y → K))
    (hA : ∀ (ρ : SD Y) (σ : Y), A (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ)
    (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β : Cochain G) (c : Y) :
    cellCup A p q F G α β c = ∑ ρ : SD Y,
      if carrier ρ = c ∧ dim ρ = dim c ∧ ρ.1.card = p + q + 1 then
        Phi A F α c (frontFace ρ.1 p) ⊗ₜ[K] Phi A G β c (backFace ρ.1 p) else 0 := by
  unfold cellCup
  refine (sheafSubdivCo_apply (F.tensor G) _ c).trans ?_
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : carrier ρ = c ∧ dim ρ = dim c
  · erw [dif_pos h]
    by_cases hc : ρ.1.card = p + q + 1
    · rw [if_pos ⟨h.1, h.2, hc⟩]
      erw [simpCup_eq _ _ p q _ _ hc]
      show TensorProduct.map (F.map _) (G.map _) _ = _
      erw [TensorProduct.map_tmul, map_E_approx A hA F α c _ (frontFace_subset _ _),
        map_E_approx A hA G β c _ (backFace_subset _ _)]
    · rw [if_neg (fun h' => hc h'.2.2)]
      erw [simpCup_zero _ _ p q _ _ hc]
      exact map_zero _
  · erw [dif_neg h]
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
    rfl

end Cell


section Cov

variable {K : Type} [Field K]
variable {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
  [PartialOrder X] [Fintype X] [CellPoset X]

lemma inj_below {P : Xt → X} (hP : IsCovering P) {a b c : Xt} (hb : b ≤ a) (hc : c ≤ a)
    (h : P b = P c) : b = c :=
  le_antisymm (hP.reflect a b c hb hc h.le) (hP.reflect a c b hc hb h.ge)

lemma lt_iff_below {P : Xt → X} (hP : IsCovering P) {a b c : Xt} (hb : b ≤ a) (hc : c ≤ a) :
    P b < P c ↔ b < c := by
  constructor
  · intro h
    exact lt_of_le_of_ne (hP.reflect a b c hb hc h.le) (fun e => h.ne (congrArg P e))
  · intro h
    exact lt_of_le_of_ne (hP.mono h.le) (fun e => h.ne (inj_below hP hb hc e))

lemma vrank_image {P : Xt → X} (hP : IsCovering P) {a : Xt} {s : Finset Xt}
    (hs : ∀ b ∈ s, b ≤ a) {v : Xt} (hv : v ∈ s) :
    vrank (s.image P) (P v) = vrank s v := by
  unfold vrank
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro b hb
    exact lt_iff_below hP (hs b hb) (hs v hv)
  · intro x hx y hy hxy
    exact inj_below hP (hs x (Finset.mem_filter.1 hx).1) (hs y (Finset.mem_filter.1 hy).1) hxy

lemma front_image {P : Xt → X} (hP : IsCovering P) {a : Xt} {s : Finset Xt}
    (hs : ∀ b ∈ s, b ≤ a) (p : ℕ) :
    frontFace (s.image P) p = (frontFace s p).image P := by
  ext y
  simp only [frontFace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hr⟩
    exact ⟨v, ⟨hv, by rwa [vrank_image hP hs hv] at hr⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, by rwa [vrank_image hP hs hv]⟩

lemma back_image {P : Xt → X} (hP : IsCovering P) {a : Xt} {s : Finset Xt}
    (hs : ∀ b ∈ s, b ≤ a) (p : ℕ) :
    backFace (s.image P) p = (backFace s p).image P := by
  ext y
  simp only [backFace, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hr⟩
    exact ⟨v, ⟨hv, by rwa [vrank_image hP hs hv] at hr⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, by rwa [vrank_image hP hs hv]⟩

lemma card_image_below {P : Xt → X} (hP : IsCovering P) {a : Xt} {s : Finset Xt}
    (hs : ∀ b ∈ s, b ≤ a) : (s.image P).card = s.card :=
  Finset.card_image_of_injOn (fun x hx y hy hxy => inj_below hP (hs x hx) (hs y hy) hxy)

lemma carrier_eq_of_top {Y : Type} [PartialOrder Y] (ρ : SD Y) {v : Y} (hv : v ∈ ρ.1)
    (htop : ∀ w ∈ ρ.1, w ≤ v) : carrier ρ = v :=
  le_antisymm (htop _ (carrier_mem ρ)) (le_carrier ρ hv)

lemma carrier_sdMap {P : Xt → X} (hP : Monotone P) (ρ : SD Xt) :
    carrier (sdMap P hP ρ) = P (carrier ρ) := by
  apply carrier_eq_of_top
  · exact Finset.mem_image_of_mem P (carrier_mem ρ)
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    exact hP (le_carrier ρ hu)

lemma pushChain_apply {Y Z : Type} [Fintype Y] (f : Y → Z) (x : Y → K) (z : Z) :
    pushChain K f x z = ∑ b ∈ Finset.univ.filter (fun b => f b = z), x b := by
  simp only [pushChain, LinearMap.pi_apply]
  rw [LinearMap.sum_apply]
  rfl

lemma acoef_push {P : Xt → X} (hP : Monotone P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hcomp : CompatibleApprox P hP A At) (ρ : SD Xt)
    (σ : X) :
    Acoef A (sdMap P hP ρ) σ = ∑ b ∈ Finset.univ.filter (fun b => P b = σ), Acoef At ρ b := by
  have h := LinearMap.congr_fun hcomp.1 (Pi.single ρ 1)
  simp only [LinearMap.comp_apply] at h
  have h2 : pushChain K (sdMap P hP) (Pi.single ρ (1 : K)) = Pi.single (sdMap P hP ρ) 1 := by
    funext ρ'
    rw [pushChain_apply]
    simp only [Pi.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [h2] at h
  have h3 := congrFun h σ
  unfold Acoef
  rw [← h3, pushChain_apply]

lemma Ec_pull {P : Xt → X} (hP : IsCovering P) (F : PSheaf K X) (α : Cochain F) {a σ : Xt}
    (h : σ ≤ a) :
    Ec (F.pullback P hP.mono) (pullCochain P hP.mono F α) a σ = Ec F α (P a) (P σ) := by
  unfold Ec
  have e2 : (if h' : P σ ≤ P a then F.map h' (α (P σ)) else 0) = F.map (hP.mono h) (α (P σ)) :=
    dif_pos (hP.mono h)
  exact (dif_pos h).trans e2.symm

lemma Phi_pull_aux {P : Xt → X} (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hcomp : CompatibleApprox P hP.mono A At)
    (hAt : ∀ (ρ : SD Xt) (σ : Xt), At (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ)
    (F : PSheaf K X) (α : Cochain F) (a : Xt) (ρt : SD Xt) (hρa : carrier ρt ≤ a) :
    ∑ σ, Acoef At ρt σ • Ec (F.pullback P hP.mono) (pullCochain P hP.mono F α) a σ =
      ∑ σ, Acoef A (sdMap P hP.mono ρt) σ • Ec F α (P a) σ := by
  have step1 : ∀ b : Xt, Acoef At ρt b • Ec (F.pullback P hP.mono) (pullCochain P hP.mono F α) a b
      = Acoef At ρt b • Ec F α (P a) (P b) := by
    intro b
    by_cases h0 : Acoef At ρt b = 0
    · rw [h0]
      exact (zero_smul _ _).trans (zero_smul _ _).symm
    · have hle : b ≤ carrier ρt := (hAt _ _ h0).1
      exact congrArg (Acoef At ρt b • ·) (Ec_pull hP F α (hle.trans hρa))
  have step2 : ∑ b : Xt, Acoef At ρt b • Ec F α (P a) (P b) =
      ∑ σ, Acoef A (sdMap P hP.mono ρt) σ • Ec F α (P a) σ := by
    simp_rw [acoef_push hP.mono hcomp ρt, Finset.sum_smul]
    rw [← Finset.sum_fiberwise Finset.univ P (fun b => Acoef At ρt b • Ec F α (P a) (P b))]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.1 hb).2]
  exact (Finset.sum_congr rfl (fun b _ => step1 b)).trans step2

lemma Phi_pull {P : Xt → X} (hP : IsCovering P) {A : (SD X → K) →ₗ[K] (X → K)}
    {At : (SD Xt → K) →ₗ[K] (Xt → K)} (hcomp : CompatibleApprox P hP.mono A At)
    (hAt : ∀ (ρ : SD Xt) (σ : Xt), At (Pi.single ρ 1) σ ≠ 0 → σ ≤ carrier ρ ∧ dim σ = dim ρ)
    (F : PSheaf K X) (α : Cochain F) (a : Xt) {s : Finset Xt} (hs : ∀ b ∈ s, b ≤ a)
    (hch : IsChain (· ≤ ·) (s : Set Xt)) :
    Phi At (F.pullback P hP.mono) (pullCochain P hP.mono F α) a s =
      Phi A F α (P a) (s.image P) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · unfold Phi
    rw [dif_neg, dif_neg]
    · rfl
    · simp [sdOSC]
    · simp [sdOSC]
  · have hf : s ∈ (sdOSC Xt).faces := ⟨hne, hch⟩
    have hf' : s.image P ∈ (sdOSC X).faces := (sdMap P hP.mono ⟨s, hf⟩).2
    unfold Phi
    rw [dif_pos hf, dif_pos hf']
    exact Phi_pull_aux hP hcomp hAt F α a ⟨s, hf⟩ (hs _ (carrier_mem _))

theorem main_eq (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A)
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) :
    pullCochain P hP.mono (F.tensor G) (cellCup A p q F G α β) =
      cellCup At p q (F.pullback P hP.mono) (G.pullback P hP.mono)
        (pullCochain P hP.mono F α) (pullCochain P hP.mono G β) := by
  funext a
  show cellCup A p q F G α β (P a) = _
  rw [cellCup_normal A hA.carrier_cond, cellCup_normal At hAt.carrier_cond]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun ρt _ => sdMap P hP.mono ρt)
  · intro ρt hρt
    rw [Finset.mem_filter] at hρt ⊢
    obtain ⟨-, hcar, hdim, hcard⟩ := hρt
    have hbelow : ∀ b ∈ ρt.1, b ≤ a := fun b hb => hcar ▸ le_carrier ρt hb
    have hcard' : (sdMap P hP.mono ρt).1.card = ρt.1.card := card_image_below hP hbelow
    refine ⟨Finset.mem_univ _, by rw [carrier_sdMap, hcar], ?_, by rw [hcard', hcard]⟩
    show (sdMap P hP.mono ρt).1.card - 1 = dim (P a)
    rw [hcard', hP.dim_eq, ← hdim]
    rfl
  · intro ρ₁ h₁ ρ₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    have hb₁ : ∀ b ∈ ρ₁.1, b ≤ a := fun b hb => h₁.2.1 ▸ le_carrier ρ₁ hb
    have hb₂ : ∀ b ∈ ρ₂.1, b ≤ a := fun b hb => h₂.2.1 ▸ le_carrier ρ₂ hb
    have himg : ρ₁.1.image P = ρ₂.1.image P := congrArg Subtype.val heq
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have : P x ∈ ρ₂.1.image P := himg ▸ Finset.mem_image_of_mem P hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [inj_below hP (hb₂ y hy) (hb₁ x hx) hyx] at hy
    · intro hx
      have : P x ∈ ρ₁.1.image P := himg.symm ▸ Finset.mem_image_of_mem P hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [inj_below hP (hb₁ y hy) (hb₂ x hx) hyx] at hy
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨-, hcar, hdim, hcard⟩ := hρ
    set s : Finset Xt := Finset.univ.filter (fun b => b ≤ a ∧ P b ∈ ρ.1) with hs_def
    have hsa : ∀ b ∈ s, b ≤ a := fun b hb => (Finset.mem_filter.1 hb).2.1
    have has : a ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hcar ▸ carrier_mem ρ⟩
    have himg : s.image P = ρ.1 := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (Finset.mem_filter.1 hb).2.2
      · intro hy
        obtain ⟨b, hba, hPb⟩ := hP.lift_below a y (hcar ▸ le_carrier ρ hy)
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hba, hPb ▸ hy⟩, hPb⟩
    have hch : IsChain (· ≤ ·) (s : Set Xt) := by
      intro b hb c hc hbc
      have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      have hc' := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      have hne : P b ≠ P c := fun e => hbc (inj_below hP hb'.2.1 hc'.2.1 e)
      rcases ρ.2.2 hb'.2.2 hc'.2.2 hne with h | h
      · exact Or.inl (hP.reflect a b c hb'.2.1 hc'.2.1 h)
      · exact Or.inr (hP.reflect a c b hc'.2.1 hb'.2.1 h)
    have hf : s ∈ (sdOSC Xt).faces := ⟨⟨a, has⟩, hch⟩
    refine ⟨⟨s, hf⟩, ?_, ?_⟩
    · have hcarS : carrier (⟨s, hf⟩ : SD Xt) = a := carrier_eq_of_top _ has hsa
      have hcardS : s.card = ρ.1.card := by rw [← himg, card_image_below hP hsa]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hcarS, ?_, ?_⟩
      · show s.card - 1 = dim a
        rw [hcardS, ← hP.dim_eq, ← hdim]
        rfl
      · show s.card = p + q + 1
        rw [hcardS, hcard]
    · apply Subtype.ext
      exact himg
  · intro ρt hρt
    rw [Finset.mem_filter] at hρt
    obtain ⟨-, hcar, -, -⟩ := hρt
    have hbelow : ∀ b ∈ ρt.1, b ≤ a := fun b hb => hcar ▸ le_carrier ρt hb
    have hch : IsChain (· ≤ ·) (ρt.1 : Set Xt) := ρt.2.2
    have e1 := Phi_pull hP hcomp hAt.carrier_cond F α a
        (fun b hb => hbelow b (frontFace_subset _ _ hb))
        (hch.mono (Finset.coe_subset.2 (frontFace_subset ρt.1 p)))
    have e2 := Phi_pull hP hcomp hAt.carrier_cond G β a
        (fun b hb => hbelow b (backFace_subset _ _ hb))
        (hch.mono (Finset.coe_subset.2 (backFace_subset ρt.1 p)))
    rw [← front_image hP hbelow] at e1
    rw [← back_image hP hbelow] at e2
    exact congrArg₂ (fun x y => x ⊗ₜ[K] y) e1 e2

end Cov

end P2M_0c98fd3d

theorem solution {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X)
    {K : Type} [Field K] [Fintype K] [CharP K 2] (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A)
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hα : IsDeg p α) (hβ : IsDeg q β) :
    pullCochain P hP.mono (F.tensor G) (cellCup A p q F G α β) =
      cellCup At p q (F.pullback P hP.mono) (G.pullback P hP.mono)
        (pullCochain P hP.mono F α) (pullCochain P hP.mono G β) :=
  P2M_0c98fd3d.main_eq P hP A hA At hAt hcomp F G p q α β
