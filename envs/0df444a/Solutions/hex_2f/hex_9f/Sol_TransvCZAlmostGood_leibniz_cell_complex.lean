-- Prove2me | solution 1 for TransvCZAlmostGood.leibniz_cell_complex
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:28:20.762709+00:00
-- url     : https://prove2.me/submissions/531f8b52-cb26-4c94-9270-2f2ad09e2157

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

open TransvCZAlmostGood

namespace P2M_2f9fa024

open Classical TensorProduct

section Gen
variable {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y] {K : Type} [Field K]

lemma sum_subtype_dite (Pr : Y → Prop) {M : Type} [AddCommMonoid M] (f : ∀ y, Pr y → M) :
    ∑ y : {y // Pr y}, f y.1 y.2 = ∑ y, if h : Pr y then f y h else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype Pr (fun y => if h : Pr y then f y h else 0)]
  have h2 : ∑ y : {y // ¬ Pr y}, (if h : Pr y.1 then f y.1 h else 0) = 0 := by
    apply Finset.sum_eq_zero; intro y _; rw [dif_neg y.2]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl; intro y _; rw [dif_pos y.2]

lemma cob_apply (F : PSheaf K Y) (α : Cochain F) (τ : Y) :
    coboundary F α τ = ∑ σ, if h : Joined σ τ then F.map h.1.le (α σ) else 0 :=
  sum_subtype_dite (fun σ => Joined σ τ) (fun σ h => F.map h.1.le (α σ))

lemma bd_apply (F : PSheaf K Y) (x : Chain F) (σ : Y) (v : F.obj σ) :
    boundary F x σ v = ∑ τ, if h : Joined σ τ then x τ (F.map h.1.le v) else 0 := by
  show (∑ τ : {τ // Joined σ τ}, (F.map τ.2.1.le).dualMap (x τ)) v = _
  rw [LinearMap.sum_apply]
  exact sum_subtype_dite (fun τ => Joined σ τ) (fun τ h => x τ (F.map h.1.le v))

lemma adj (F : PSheaf K Y) (α : Cochain F) (x : Chain F) :
    pairing F α (boundary F x) = pairing F (coboundary F α) x := by
  unfold pairing
  simp only [bd_apply, cob_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro τ _
  apply Finset.sum_congr rfl; intro σ _
  by_cases h : Joined σ τ <;> simp [h]

lemma nondeg (G : PSheaf K Y) (x y : Chain G)
    (h : ∀ β : Cochain G, pairing G β x = pairing G β y) : x = y := by
  funext σ; apply LinearMap.ext; intro v
  have key : ∀ z : Chain G, pairing G (Pi.single σ v) z = z σ v := by
    intro z
    unfold pairing
    rw [Finset.sum_eq_single σ]
    · rw [Pi.single_eq_same]
    · intro τ _ hτ; rw [Pi.single_eq_of_ne hτ, map_zero]
    · intro hσ; exact absurd (Finset.mem_univ σ) hσ
  rw [← key x, ← key y, h]

lemma pairing_add (G : PSheaf K Y) (β : Cochain G) (x y : Chain G) :
    pairing G β (x + y) = pairing G β x + pairing G β y := by
  unfold pairing; simp [Finset.sum_add_distrib]

lemma pairing_add_left (G : PSheaf K Y) (β γ : Cochain G) (x : Chain G) :
    pairing G (β + γ) x = pairing G β x + pairing G γ x := by
  unfold pairing; simp [Finset.sum_add_distrib]

end Gen

section Sd
variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X] {K : Type} [Field K]

lemma SA (A : (SD X → K) →ₗ[K] (X → K)) (G : PSheaf K X) (z : Chain (sdSheaf G)) (σ : X)
    (g : G.obj σ) :
    sheafApprox A G z σ g =
      ∑ ρ : SD X, if h : σ ≤ carrier ρ then Acoef A ρ σ * z ρ (G.map h g) else 0 := by
  simp only [sheafApprox, LinearMap.pi_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : σ ≤ carrier ρ <;> simp only [h, ↓reduceDIte] <;> rfl

lemma SAco (A : (SD X → K) →ₗ[K] (X → K)) (F : PSheaf K X) (α : Cochain F) (ρ : SD X) :
    (sheafApproxCo A F α ρ : F.obj (carrier ρ)) =
      ∑ σ : X, if h : σ ≤ carrier ρ then Acoef A ρ σ • F.map h (α σ) else 0 := by
  simp only [sheafApproxCo, LinearMap.pi_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ ≤ carrier ρ <;> simp only [h, ↓reduceDIte] <;> rfl

lemma SS (F : PSheaf K X) (x : Chain F) (ρ : SD X) :
    sheafSubdiv F x ρ = if dim ρ = dim (carrier ρ) then x (carrier ρ) else 0 := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  by_cases h : dim ρ = dim (carrier ρ) <;> simp only [h, ↓reduceIte] <;> rfl

lemma SSco (F : PSheaf K X) (γ : Cochain (sdSheaf F)) (σ : X) :
    sheafSubdivCo F γ σ = ∑ ρ : SD X, if h : carrier ρ = σ ∧ dim ρ = dim σ then
      F.map (le_of_eq h.1) (γ ρ) else 0 := by
  simp only [sheafSubdivCo, LinearMap.pi_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : carrier ρ = σ ∧ dim ρ = dim σ <;> simp only [h, ↓reduceDIte] <;> rfl

lemma acoef_zero {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A) {τ : SD X} {σ : X}
    (h : ¬ σ ≤ carrier τ) : Acoef A τ σ = 0 := by
  by_contra hne
  exact h (hA.carrier_cond τ σ hne).1

lemma pair_A (A : (SD X → K) →ₗ[K] (X → K)) (F : PSheaf K X) (α : Cochain F)
    (z : Chain (sdSheaf F)) :
    pairing (sdSheaf F) (sheafApproxCo A F α) z = pairing F α (sheafApprox A F z) := by
  unfold pairing
  simp only [SA]
  have hz : ∀ ρ : SD X, z ρ (sheafApproxCo A F α ρ) = ∑ σ : X,
      if h : σ ≤ carrier ρ then Acoef A ρ σ * z ρ (F.map h (α σ)) else 0 := by
    intro ρ
    rw [SAco]
    erw [map_sum]
    apply Finset.sum_congr rfl; intro σ _
    by_cases h : σ ≤ carrier ρ <;> simp only [h, ↓reduceDIte]
    · exact map_smul (z ρ) _ _
    · exact map_zero (z ρ)
  simp only [hz]
  exact Finset.sum_comm

lemma pair_S (F : PSheaf K X) (γ : Cochain (sdSheaf F)) (x : Chain F) :
    pairing (sdSheaf F) γ (sheafSubdiv F x) = pairing F (sheafSubdivCo F γ) x := by
  unfold pairing
  simp only [SS, SSco, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ρ _
  rw [Finset.sum_eq_single (carrier ρ)]
  · by_cases h : dim ρ = dim (carrier ρ)
    · simp only [h, ↓reduceIte, and_self, ↓reduceDIte, F.map_id]
      rfl
    · simp only [h, ↓reduceIte, and_false, ↓reduceDIte, map_zero]
      rfl
  · intro σ _ hσ
    have : ¬ (carrier ρ = σ ∧ dim ρ = dim σ) := fun h' => hσ h'.1.symm
    simp only [this, ↓reduceDIte, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end Sd

section C1sec
variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X] {K : Type} [Field K]

noncomputable def vc (F : PSheaf K X) (α : Cochain F) (c : X) (σ : X) : F.obj c :=
  if h : σ ≤ c then F.map h (α σ) else 0

noncomputable def W (A : (SD X → K) →ₗ[K] (X → K)) (F : PSheaf K X) (α : Cochain F)
    (τ : SD X) (c : X) : F.obj c :=
  ∑ σ : X, Acoef A τ σ • vc F α c σ

lemma N1 {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A) (F : PSheaf K X)
    (α : Cochain F) (τ : SD X) (c : X) (h : carrier τ ≤ c) :
    F.map h (sheafApproxCo A F α τ) = W A F α τ c := by
  rw [SAco]
  unfold W
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h' : σ ≤ carrier τ
  · simp only [h', ↓reduceDIte]
    unfold vc
    rw [dif_pos (h'.trans h), map_smul, ← LinearMap.comp_apply, ← F.map_comp]
  · simp only [h', ↓reduceDIte]
    rw [acoef_zero hA h', zero_smul, map_zero]

lemma scalar_id {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A) (ρ' : SD X) (σ : X) :
    ∑ ρ : SD X, (if Joined ρ ρ' then Acoef A ρ σ else 0) =
      ∑ τ : X, (if Joined σ τ then Acoef A ρ' τ else 0) := by
  have h := congrArg (fun f => f (Pi.single ρ' 1) σ) hA.chain_map
  simp only [LinearMap.comp_apply] at h
  have hb : bdry K (Pi.single ρ' (1:K)) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ => Joined ρ ρ'), Pi.single ρ 1 := by
    funext ρ
    simp [bdry, Pi.single_apply, Finset.sum_apply]
  rw [hb, map_sum] at h
  simp only [bdry, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  exact h.symm

lemma C1 {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A) (F : PSheaf K X)
    (α : Cochain F) :
    coboundary (sdSheaf F) (sheafApproxCo A F α) = sheafApproxCo A F (coboundary F α) := by
  funext ρ'
  have hL : coboundary (sdSheaf F) (sheafApproxCo A F α) ρ' =
      ∑ σ : X, (∑ ρ : SD X, if Joined ρ ρ' then Acoef A ρ σ else 0) • vc F α (carrier ρ') σ := by
    rw [cob_apply]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ρ _
    by_cases h : Joined ρ ρ'
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact N1 hA F α ρ (carrier ρ') (carrier_monotone h.1.le)
    · simp only [h, ↓reduceDIte, ↓reduceIte, zero_smul, Finset.sum_const_zero]
      try rfl
  have hR : sheafApproxCo A F (coboundary F α) ρ' =
      ∑ σ : X, (∑ τ : X, if Joined σ τ then Acoef A ρ' τ else 0) • vc F α (carrier ρ') σ := by
    rw [SAco]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _
    by_cases h : τ ≤ carrier ρ'
    · simp only [h, ↓reduceDIte]
      rw [cob_apply, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro σ _
      by_cases hj : Joined σ τ
      · simp only [hj, ↓reduceDIte, ↓reduceIte]
        unfold vc
        rw [dif_pos (hj.1.le.trans h), ← LinearMap.comp_apply, ← F.map_comp]
      · simp only [hj, ↓reduceDIte, ↓reduceIte, map_zero, smul_zero, zero_smul]
        try rfl
    · simp only [h, ↓reduceDIte, acoef_zero hA h, zero_smul, ite_self, Finset.sum_const_zero]
      try rfl
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro σ _
  rw [scalar_id hA ρ' σ]

end C1sec

section Simp
variable {V : Type} [PartialOrder V] [Fintype V] [CellPoset V] {K : Type} [Field K]

omit [Fintype V] [CellPoset V] in
lemma top_mem_back (σ : SD V) (p q : ℕ) (hc : σ.1.card = p + q + 1) :
    carrier σ ∈ backFace σ.1 p := by
  simp only [backFace, Finset.mem_filter]
  refine ⟨carrier_mem σ, ?_⟩
  unfold vrank
  have : σ.1.filter (· < carrier σ) = σ.1.erase (carrier σ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hlt⟩; exact ⟨hlt.ne, hy⟩
    · rintro ⟨hne, hy⟩; exact ⟨hy, lt_of_le_of_ne (le_carrier σ hy) hne⟩
  rw [this, Finset.card_erase_of_mem (carrier_mem σ)]
  omega

omit [Fintype V] [CellPoset V] in
lemma carrier_eq_of_back (σ ρ : SD V) (p q : ℕ) (hc : σ.1.card = p + q + 1)
    (hb : backFace σ.1 p = ρ.1) : carrier σ = carrier ρ := by
  have h1 : carrier σ ∈ ρ.1 := hb ▸ top_mem_back σ p q hc
  have h2 : ρ.1 ⊆ σ.1 := hb ▸ Finset.filter_subset _ _
  exact le_antisymm (le_carrier ρ h1) (le_carrier σ (h2 (carrier_mem ρ)))

omit [Fintype V] [CellPoset V] in
lemma back_mem_faces (σ : SD V) (p q : ℕ) (hc : σ.1.card = p + q + 1) :
    backFace σ.1 p ∈ (sdOSC V).faces :=
  ⟨⟨carrier σ, top_mem_back σ p q hc⟩, σ.2.2.mono (by exact_mod_cast Finset.filter_subset _ _)⟩

omit [Fintype V] [CellPoset V] in
lemma front_mem_faces (σ : SD V) (p : ℕ) : frontFace σ.1 p ∈ (sdOSC V).faces := by
  refine ⟨?_, σ.2.2.mono (by exact_mod_cast Finset.filter_subset _ _)⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image σ.1 (vrank σ.1) σ.2.1
  refine ⟨v, ?_⟩
  simp only [frontFace, Finset.mem_filter]
  refine ⟨hv, ?_⟩
  have h0 : vrank σ.1 v = 0 := by
    unfold vrank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hwv
    have hlt : vrank σ.1 w < vrank σ.1 v := by
      unfold vrank
      apply Finset.card_lt_card
      refine ⟨fun u hu => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_trans hu.2 hwv⟩
      · have := hsub (Finset.mem_filter.2 ⟨hw, hwv⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
    exact absurd (hmin w hw) (not_le.2 hlt)
  omega

noncomputable def frontSD (σ : SD V) (p : ℕ) : SD V := ⟨frontFace σ.1 p, front_mem_faces σ p⟩

omit [Fintype V] [CellPoset V] in
lemma frontSD_le (σ : SD V) (p : ℕ) : frontSD σ p ≤ σ := Finset.filter_subset _ _

noncomputable def gm (G : PSheaf K V) {b : V} (g : G.obj b) (c : V) : G.obj c :=
  if h : b ≤ c then G.map h g else 0

omit [Fintype V] [CellPoset V] in
lemma gm_eq (G : PSheaf K V) {b c : V} (g : G.obj b) (h : b ≤ c) : gm G g c = G.map h g := by
  unfold gm; rw [dif_pos h]

lemma capGen (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F))
    (y : Chain (sdSheaf (F.tensor G))) (ρ : SD V) {b : V} (g : G.obj b)
    (h1 : b ≤ carrier ρ) :
    simpCap (sdOSC V) p q (sdSheaf F) (sdSheaf G) a y ρ (G.map h1 g) =
      ∑ σ : SD V, if σ.1.card = p + q + 1 ∧ backFace σ.1 p = ρ.1 then
        y σ (F.map (carrier_monotone (frontSD_le σ p)) (a (frontSD σ p)) ⊗ₜ[K]
          gm G g (carrier σ))
      else 0 := by
  unfold simpCap
  refine (LinearMap.sum_apply _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  beta_reduce
  by_cases hσ : σ.1.card = p + q + 1 ∧ backFace σ.1 p = ρ.1
  · have hle : b ≤ carrier σ := h1.trans (le_of_eq (carrier_eq_of_back σ ρ p q hσ.1 hσ.2).symm)
    have hρσ : carrier ρ ≤ carrier σ := le_of_eq (carrier_eq_of_back σ ρ p q hσ.1 hσ.2).symm
    simp only [hσ, front_mem_faces σ p, and_self, ↓reduceDIte, ↓reduceIte]
    rw [gm_eq G g hle, show G.map hle g = G.map hρσ (G.map h1 g) by
      rw [← LinearMap.comp_apply, ← G.map_comp]]
    rfl
  · simp only [hσ, ↓reduceDIte, ↓reduceIte]
    rfl

lemma P3 (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F)) (b : Cochain (sdSheaf G))
    (y : Chain (sdSheaf (F.tensor G))) :
    pairing (sdSheaf G) b (simpCap (sdOSC V) p q (sdSheaf F) (sdSheaf G) a y) =
      pairing (sdSheaf (F.tensor G)) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) y := by
  unfold pairing
  have hL : ∀ τ : SD V, simpCap (sdOSC V) p q (sdSheaf F) (sdSheaf G) a y τ (b τ) =
      ∑ σ : SD V, if σ.1.card = p + q + 1 ∧ backFace σ.1 p = τ.1 then
        y σ (F.map (carrier_monotone (frontSD_le σ p)) (a (frontSD σ p)) ⊗ₜ[K]
          gm G (b τ) (carrier σ)) else 0 := by
    intro τ
    have e : G.map (le_refl (carrier τ)) (b τ) = b τ := by rw [G.map_id]; rfl
    have := capGen p q F G a y τ (b τ) (le_refl (carrier τ))
    rw [e] at this
    exact this
  refine (Finset.sum_congr rfl (fun τ _ => hL τ)).trans ?_
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl; intro σ _
  by_cases hc : σ.1.card = p + q + 1
  · rw [Finset.sum_eq_single ⟨backFace σ.1 p, back_mem_faces σ p q hc⟩]
    · have hle : carrier (⟨backFace σ.1 p, back_mem_faces σ p q hc⟩ : SD V) ≤ carrier σ :=
        le_carrier σ (Finset.filter_subset _ _ (carrier_mem _))
      have hg := gm_eq G (b ⟨backFace σ.1 p, back_mem_faces σ p q hc⟩) hle
      simp only [hc, true_and, ↓reduceIte]
      rw [hg]
      unfold simpCup
      simp only [hc, ↓reduceIte, front_mem_faces σ p, back_mem_faces σ p q hc, ↓reduceDIte]
      rfl
    · intro τ _ hτ
      have : ¬ (σ.1.card = p + q + 1 ∧ backFace σ.1 p = τ.1) := by
        rintro ⟨_, h2⟩; exact hτ (Subtype.ext h2.symm)
      simp only [this, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b σ = 0 := by
      unfold simpCup; simp only [hc, ↓reduceIte]
    rw [h0]
    refine (Finset.sum_eq_zero ?_).trans (map_zero (y σ)).symm
    intro τ _
    simp only [hc, false_and, ↓reduceIte]

end Simp

section Vrank
variable {V : Type} [PartialOrder V]

lemma vrank_lt_iff {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v w : V} (hv : v ∈ s)
    (hw : w ∈ s) : vrank s v < vrank s w ↔ v < w := by
  constructor
  · intro h
    by_contra hvw
    have hwv : w ≤ v := by
      by_cases e : v = w
      · exact e ▸ le_rfl
      · rcases hs hv hw e with h1 | h1
        · exact absurd (lt_of_le_of_ne h1 e) hvw
        · exact h1
    have : vrank s w ≤ vrank s v := by
      unfold vrank
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_of_lt_of_le hu.2 hwv⟩
    omega
  · intro h
    unfold vrank
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_trans hu.2 h⟩
    · have := hsub (Finset.mem_filter.2 ⟨hv, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.1 this).2

lemma vrank_inj {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v w : V} (hv : v ∈ s)
    (hw : w ∈ s) (h : vrank s v = vrank s w) : v = w := by
  by_contra e
  rcases hs hv hw e with h1 | h1
  · have := (vrank_lt_iff hs hv hw).2 (lt_of_le_of_ne h1 e); omega
  · have := (vrank_lt_iff hs hw hv).2 (lt_of_le_of_ne h1 (Ne.symm e)); omega

lemma vrank_erase {s : Finset V} {v w : V} (hv : v ∈ s) (hwv : w ≠ v) :
    vrank (s.erase v) w = if v < w then vrank s w - 1 else vrank s w := by
  unfold vrank
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, h⟩)]
  · rw [Finset.erase_eq_of_notMem]
    intro hm; exact h (Finset.mem_filter.1 hm).2

lemma exists_vrank {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {r : ℕ} (hr : r < s.card) :
    ∃ v ∈ s, vrank s v = r := by
  have hsub : s.image (vrank s) ⊆ Finset.range s.card := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range]
    unfold vrank
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.1 (hsub hv)).2
  have hcard : (s.image (vrank s)).card = s.card :=
    Finset.card_image_of_injOn (fun v hv w hw h => vrank_inj hs hv hw h)
  have heq : s.image (vrank s) = Finset.range s.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have : r ∈ s.image (vrank s) := by rw [heq]; exact Finset.mem_range.2 hr
  obtain ⟨v, hv, hvr⟩ := Finset.mem_image.1 this
  exact ⟨v, hv, hvr⟩

lemma lt_of_ne_not_lt {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {u w : V} (hu : u ∈ s)
    (hw : w ∈ s) (hne : u ≠ w) (h : ¬ w < u) : u < w := by
  rcases hs hu hw hne with h1 | h1
  · exact lt_of_le_of_ne h1 hne
  · exact absurd (lt_of_le_of_ne h1 (Ne.symm hne)) h

lemma front_erase_lo {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hp : vrank s w ≤ p) : frontFace (s.erase w) p = (frontFace s (p + 1)).erase w := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    rw [vrank_erase hw hne] at hr
    refine ⟨hne, hu, ?_⟩
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase hw hne]
    split_ifs with h
    · omega
    · have := (vrank_lt_iff hs hu hw).2 (lt_of_ne_not_lt hs hu hw hne h); omega

lemma back_erase_lo {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hp : vrank s w ≤ p) : backFace (s.erase w) p = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    rw [vrank_erase hw hne] at hr
    refine ⟨hu, ?_⟩
    split_ifs at hr with h
    · have := (vrank_lt_iff hs hw hu).2 h; omega
    · have := (vrank_lt_iff hs hu hw).2 (lt_of_ne_not_lt hs hu hw hne h); omega
  · rintro ⟨hu, hr⟩
    have hne : u ≠ w := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase hw hne]
    split_ifs with h
    · omega
    · have := (vrank_lt_iff hs hu hw).2 (lt_of_ne_not_lt hs hu hw hne h); omega

lemma front_erase_hi {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hp : p + 1 ≤ vrank s w) : frontFace (s.erase w) p = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    rw [vrank_erase hw hne] at hr
    refine ⟨hu, ?_⟩
    split_ifs at hr with h
    · have := (vrank_lt_iff hs hw hu).2 h; omega
    · exact hr
  · rintro ⟨hu, hr⟩
    have hne : u ≠ w := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase hw hne]
    split_ifs with h
    · omega
    · exact hr

lemma back_erase_hi {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hp : p + 1 ≤ vrank s w) : backFace (s.erase w) p = (backFace s p).erase w := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    rw [vrank_erase hw hne] at hr
    refine ⟨hne, hu, ?_⟩
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase hw hne]
    split_ifs with h
    · have := (vrank_lt_iff hs hw hu).2 h; omega
    · exact hr

lemma front_succ_erase {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hp : vrank s v = p + 1) : (frontFace s (p + 1)).erase v = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    have : vrank s u ≠ p + 1 := fun h => hne (vrank_inj hs hu hv (h.trans hp.symm))
    omega
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

lemma back_erase_bot {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hp : vrank s v = p) : (backFace s p).erase v = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    have : vrank s u ≠ p := fun h => hne (vrank_inj hs hu hv (h.trans hp.symm))
    omega
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

lemma sum_split {M : Type} [AddCommMonoid M] (s : Finset V) (p : ℕ) (f : V → M) :
    ∑ w ∈ s, f w = ∑ w ∈ frontFace s p, f w + ∑ w ∈ backFace s (p + 1), f w := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun w => vrank s w ≤ p)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  unfold backFace
  apply Finset.filter_congr
  intro x _; omega

end Vrank

section Ex
variable {V : Type} [PartialOrder V] [Fintype V] [CellPoset V] {K : Type} [Field K]

noncomputable def ex (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ : SD V) (s : Finset V) :
    H.obj (carrier σ) :=
  if h : s ∈ (sdOSC V).faces ∧ s ⊆ σ.1 then
    H.map (le_carrier σ (h.2 (carrier_mem (⟨s, h.1⟩ : SD V)))) (c ⟨s, h.1⟩)
  else 0

lemma ex_of (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ τ : SD V) (hτ : τ.1 ⊆ σ.1)
    (h : carrier τ ≤ carrier σ) : H.map h (c τ) = ex H c σ τ.1 := by
  unfold ex
  rw [dif_pos ⟨τ.2, hτ⟩]
  rfl

lemma ex_self (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ : SD V) : ex H c σ σ.1 = c σ := by
  rw [← ex_of H c σ σ subset_rfl le_rfl, H.map_id]; rfl

lemma ex_not_face (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ : SD V) (s : Finset V)
    (h : s ∉ (sdOSC V).faces) : ex H c σ s = 0 := by
  unfold ex; rw [dif_neg (fun h' => h h'.1)]

lemma sd_lt_iff (ρ τ : SD V) : ρ < τ ↔ ρ.1 ⊂ τ.1 := Iff.rfl

lemma sd_dim (ρ : SD V) : dim ρ = ρ.1.card - 1 := rfl

lemma card_pos_sd (ρ : SD V) : 0 < ρ.1.card := Finset.card_pos.2 ρ.2.1

lemma joined_sd_iff (ρ τ : SD V) : TransvCZAlmostGood.Joined (X := SD V) ρ τ ↔ ρ.1 ⊂ τ.1 ∧ τ.1.card = ρ.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [sd_lt_iff, sd_dim, sd_dim]
  have := card_pos_sd ρ
  have := card_pos_sd τ
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

lemma sum_joined {M : Type} [AddCommMonoid M] (τ : SD V) (f : Finset V → M)
    (hf : ∀ s, s ∉ (sdOSC V).faces → f s = 0) :
    ∑ w ∈ τ.1, f (τ.1.erase w) = ∑ ρ : SD V, if TransvCZAlmostGood.Joined (X := SD V) ρ τ then f ρ.1 else 0 := by
  have hface : ∀ w, f (τ.1.erase w) ≠ 0 → τ.1.erase w ∈ (sdOSC V).faces := by
    intro w hw; by_contra hc; exact hw (hf _ hc)
  apply Finset.sum_bij_ne_zero (fun w _ hw => (⟨τ.1.erase w, hface w hw⟩ : SD V))
  · intro _ _ _; exact Finset.mem_univ _
  · intro w₁ h₁ _ w₂ _ _ he
    have := congrArg Subtype.val he
    exact (Finset.erase_inj _ h₁).1 this
  · intro ρ _ hρ
    by_cases hj : TransvCZAlmostGood.Joined (X := SD V) ρ τ
    · rw [if_pos hj] at hρ
      obtain ⟨hsub, hcard⟩ := (joined_sd_iff ρ τ).1 hj
      obtain ⟨w, hwτ, hwρ⟩ := Finset.exists_of_ssubset hsub
      have heq : τ.1.erase w = ρ.1 := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          exact Finset.mem_erase.2 ⟨fun e => hwρ (e ▸ hu), hsub.1 hu⟩
        · rw [Finset.card_erase_of_mem hwτ]; omega
      refine ⟨w, hwτ, by rw [heq]; exact hρ, Subtype.ext heq⟩
    · rw [if_neg hj] at hρ; exact absurd rfl hρ
  · intro w hw hne
    have hj : TransvCZAlmostGood.Joined (X := SD V) (⟨τ.1.erase w, hface w hne⟩ : SD V) τ := by
      have hpos := Finset.card_pos.2 (hface w hne).1
      rw [Finset.card_erase_of_mem hw] at hpos
      refine (joined_sd_iff _ τ).2 ⟨Finset.erase_ssubset hw, ?_⟩
      show τ.1.card = (τ.1.erase w).card + 1
      rw [Finset.card_erase_of_mem hw]; omega
    rw [if_pos hj]

lemma cob_ex (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ τ : SD V) (hτ : τ.1 ⊆ σ.1)
    (h : carrier τ ≤ carrier σ) :
    H.map h (coboundary (sdSheaf H) c τ) = ∑ w ∈ τ.1, ex H c σ (τ.1.erase w) := by
  rw [sum_joined τ (ex H c σ) (ex_not_face H c σ), cob_apply]
  erw [map_sum]
  apply Finset.sum_congr rfl; intro ρ _
  by_cases hj : TransvCZAlmostGood.Joined (X := SD V) ρ τ
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    have hρτ : ρ.1 ⊆ τ.1 := hj.1.le
    have hc1 : carrier ρ ≤ carrier τ := le_carrier τ (hρτ (carrier_mem ρ))
    rw [← ex_of H c σ ρ (hρτ.trans hτ) (hc1.trans h)]
    have e : ∀ x : H.obj (carrier ρ), H.map h (H.map hc1 x) = H.map (hc1.trans h) x :=
      fun x => by rw [← LinearMap.comp_apply, ← H.map_comp]
    exact e (c ρ)
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    exact map_zero _

lemma ex_cob (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ : SD V) (s : Finset V) :
    ex H (coboundary (sdSheaf H) c) σ s =
      if s ∈ (sdOSC V).faces ∧ s ⊆ σ.1 then ∑ w ∈ s, ex H c σ (s.erase w) else 0 := by
  by_cases hs : s ∈ (sdOSC V).faces ∧ s ⊆ σ.1
  · rw [if_pos hs]
    have := cob_ex H c σ ⟨s, hs.1⟩ hs.2 (le_carrier σ (hs.2 (carrier_mem (⟨s, hs.1⟩ : SD V))))
    rw [ex_of H _ σ ⟨s, hs.1⟩ hs.2] at this
    exact this
  · rw [if_neg hs]; unfold ex; rw [dif_neg hs]

end Ex

section C3sec
variable {V : Type} [PartialOrder V] [Fintype V] [CellPoset V] {K : Type} [Field K]

omit [Fintype V] [CellPoset V] in
lemma map_map (H : PSheaf K V) {x y z : V} (h1 : x ≤ y) (h2 : y ≤ z) (u : H.obj x) :
    H.map h2 (H.map h1 u) = H.map (h1.trans h2) u := by
  rw [← LinearMap.comp_apply, ← H.map_comp]

lemma ex_map (H : PSheaf K V) (c : Cochain (sdSheaf H)) (σ : SD V) (t : Finset V)
    (ht : t ∈ (sdOSC V).faces) (hts : t ⊆ σ.1) {y : V} (h1 : carrier (⟨t, ht⟩ : SD V) ≤ y)
    (h2 : y ≤ carrier σ) : H.map h2 (H.map h1 (c ⟨t, ht⟩)) = ex H c σ t := by
  rw [← ex_of H c σ ⟨t, ht⟩ hts (h1.trans h2)]
  exact map_map H h1 h2 _

lemma cup_ex (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F)) (b : Cochain (sdSheaf G))
    (σ : SD V) (s : Finset V) (hs : s ⊆ σ.1) :
    ex (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ s =
      if s ∈ (sdOSC V).faces ∧ s.card = p + q + 1 then
        ex F a σ (frontFace s p) ⊗ₜ[K] ex G b σ (backFace s p) else 0 := by
  by_cases hf : s ∈ (sdOSC V).faces
  · have hcar : carrier (⟨s, hf⟩ : SD V) ≤ carrier σ := le_carrier σ (hs (carrier_mem _))
    rw [← ex_of (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ ⟨s, hf⟩
      hs hcar]
    by_cases hc : s.card = p + q + 1
    · rw [if_pos ⟨hf, hc⟩]
      have hfr : frontFace s p ⊆ s := Finset.filter_subset _ _
      have hbk : backFace s p ⊆ s := Finset.filter_subset _ _
      have h1 : carrier (⟨frontFace s p, front_mem_faces ⟨s, hf⟩ p⟩ : SD V) ≤
          carrier (⟨s, hf⟩ : SD V) := le_carrier _ (hfr (carrier_mem _))
      have h2 : carrier (⟨backFace s p, back_mem_faces ⟨s, hf⟩ p q hc⟩ : SD V) ≤
          carrier (⟨s, hf⟩ : SD V) := le_carrier _ (hbk (carrier_mem _))
      rw [← ex_map F a σ _ (front_mem_faces ⟨s, hf⟩ p) (hfr.trans hs) h1 hcar,
        ← ex_map G b σ _ (back_mem_faces ⟨s, hf⟩ p q hc) (hbk.trans hs) h2 hcar]
      unfold simpCup
      simp only [hc, ↓reduceIte, front_mem_faces ⟨s, hf⟩ p, back_mem_faces ⟨s, hf⟩ p q hc,
        ↓reduceDIte]
      exact TensorProduct.map_tmul _ _ _ _
    · rw [if_neg (fun h => hc h.2)]
      unfold simpCup
      simp only [hc, ↓reduceIte]
      exact map_zero _
  · rw [ex_not_face (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ s hf,
      if_neg (fun h => hf h.1)]
    rfl

lemma cup_at (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F)) (b : Cochain (sdSheaf G))
    (σ : SD V) :
    simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b σ =
      if σ.1.card = p + q + 1 then
        ex F a σ (frontFace σ.1 p) ⊗ₜ[K] ex G b σ (backFace σ.1 p) else 0 := by
  have := cup_ex p q F G a b σ σ.1 subset_rfl
  rw [ex_self (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ] at this
  rw [this]
  by_cases hc : σ.1.card = p + q + 1
  · rw [if_pos ⟨σ.2, hc⟩, if_pos hc]
  · rw [if_neg (fun h => hc h.2), if_neg hc]

lemma add_self_eq_zero' [CharP K 2] {M : Type} [AddCommGroup M] [Module K M] (x : M) :
    x + x = 0 := by
  rw [← two_smul K x, show (2 : K) = 0 from CharTwo.two_eq_zero, zero_smul]

omit [Fintype V] [CellPoset V] in
lemma comb_id [CharP K 2] {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (S : Finset V) (hs : IsChain (· ≤ ·) (S : Set V)) (p q : ℕ)
    (hcS : S.card = p + q + 2) (fa : Finset V → M) (fb : Finset V → N) :
    ∑ w ∈ S, fa (frontFace (S.erase w) p) ⊗ₜ[K] fb (backFace (S.erase w) p) =
      (∑ w ∈ frontFace S (p + 1), fa ((frontFace S (p + 1)).erase w)) ⊗ₜ[K]
          fb (backFace S (p + 1)) +
        fa (frontFace S p) ⊗ₜ[K] (∑ w ∈ backFace S p, fb ((backFace S p).erase w)) := by
  rw [sum_split S p]
  have hT1 : ∀ w ∈ frontFace S p, fa (frontFace (S.erase w) p) ⊗ₜ[K]
      fb (backFace (S.erase w) p) =
      fa ((frontFace S (p + 1)).erase w) ⊗ₜ[K] fb (backFace S (p + 1)) := by
    intro w hw
    obtain ⟨hwσ, hwr⟩ := Finset.mem_filter.1 hw
    rw [front_erase_lo hs hwσ hwr, back_erase_lo hs hwσ hwr]
  have hT2 : ∀ w ∈ backFace S (p + 1), fa (frontFace (S.erase w) p) ⊗ₜ[K]
      fb (backFace (S.erase w) p) =
      fa (frontFace S p) ⊗ₜ[K] fb ((backFace S p).erase w) := by
    intro w hw
    obtain ⟨hwσ, hwr⟩ := Finset.mem_filter.1 hw
    rw [front_erase_hi hs hwσ hwr, back_erase_hi hs hwσ hwr]
  rw [Finset.sum_congr rfl hT1, Finset.sum_congr rfl hT2]
  obtain ⟨v₁, hv₁, hr₁⟩ := exists_vrank hs (r := p + 1) (by omega)
  obtain ⟨v₀, hv₀, hr₀⟩ := exists_vrank hs (r := p) (by omega)
  have hm₁ : v₁ ∈ frontFace S (p + 1) := Finset.mem_filter.2 ⟨hv₁, by omega⟩
  have hm₀ : v₀ ∈ backFace S p := Finset.mem_filter.2 ⟨hv₀, by omega⟩
  rw [← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₀,
    front_succ_erase hs hv₁ hr₁, back_erase_bot hs hv₀ hr₀]
  rw [add_tmul, tmul_add, sum_tmul, tmul_sum]
  set X1 := fa (frontFace S p) ⊗ₜ[K] fb (backFace S (p + 1))
  set S1 := ∑ w ∈ frontFace S p, fa ((frontFace S (p + 1)).erase w) ⊗ₜ[K] fb (backFace S (p + 1))
  set S2 := ∑ w ∈ backFace S (p + 1), fa (frontFace S p) ⊗ₜ[K] fb ((backFace S p).erase w)
  have hx : X1 + X1 = 0 := add_self_eq_zero' (K := K) X1
  calc S1 + S2 = (X1 + X1) + S1 + S2 := by rw [hx, zero_add]
    _ = X1 + S1 + (X1 + S2) := by abel

lemma C3 [CharP K 2] (p q : ℕ) (F G : PSheaf K V) (a : Cochain (sdSheaf F))
    (b : Cochain (sdSheaf G)) :
    coboundary (sdSheaf (F.tensor G)) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) =
      simpCup (sdOSC V) (p + 1) q (sdSheaf F) (sdSheaf G) (coboundary (sdSheaf F) a) b +
      simpCup (sdOSC V) p (q + 1) (sdSheaf F) (sdSheaf G) a (coboundary (sdSheaf G) b) := by
  funext σ
  have hL : coboundary (sdSheaf (F.tensor G))
      (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ =
      ∑ w ∈ σ.1, ex (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ
        (σ.1.erase w) := by
    have := cob_ex (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ σ
      subset_rfl le_rfl
    rw [(F.tensor G).map_id] at this
    exact this
  have hfr1 : frontFace σ.1 (p + 1) ∈ (sdOSC V).faces ∧ frontFace σ.1 (p + 1) ⊆ σ.1 :=
    ⟨front_mem_faces σ (p + 1), Finset.filter_subset _ _⟩
  have hR1 : simpCup (sdOSC V) (p + 1) q (sdSheaf F) (sdSheaf G) (coboundary (sdSheaf F) a) b σ =
      if σ.1.card = p + q + 2 then
        (∑ w ∈ frontFace σ.1 (p + 1), ex F a σ ((frontFace σ.1 (p + 1)).erase w)) ⊗ₜ[K]
          ex G b σ (backFace σ.1 (p + 1)) else 0 := by
    rw [cup_at, ex_cob, if_pos hfr1]
    by_cases hc : σ.1.card = p + q + 2
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc]
  have hR2 : simpCup (sdOSC V) p (q + 1) (sdSheaf F) (sdSheaf G) a (coboundary (sdSheaf G) b) σ =
      if σ.1.card = p + q + 2 then
        ex F a σ (frontFace σ.1 p) ⊗ₜ[K]
          (∑ w ∈ backFace σ.1 p, ex G b σ ((backFace σ.1 p).erase w)) else 0 := by
    by_cases hc : σ.1.card = p + q + 2
    · have hbk : backFace σ.1 p ∈ (sdOSC V).faces ∧ backFace σ.1 p ⊆ σ.1 :=
        ⟨back_mem_faces σ p (q + 1) (by omega), Finset.filter_subset _ _⟩
      rw [cup_at, ex_cob, if_pos hbk]
      rw [if_pos (by omega), if_pos hc]
    · rw [cup_at, if_neg (by omega), if_neg hc]
  rw [Pi.add_apply, hL, hR1, hR2]
  by_cases hc : σ.1.card = p + q + 2
  · rw [if_pos hc, if_pos hc]
    have hs := σ.2.2
    have hT : ∀ w ∈ σ.1, ex (F.tensor G) (simpCup (sdOSC V) p q (sdSheaf F) (sdSheaf G) a b) σ
        (σ.1.erase w) = ex F a σ (frontFace (σ.1.erase w) p) ⊗ₜ[K]
          ex G b σ (backFace (σ.1.erase w) p) := by
      intro w hw
      rw [cup_ex p q F G a b σ _ (Finset.erase_subset _ _)]
      have hcard : (σ.1.erase w).card = p + q + 1 := by
        rw [Finset.card_erase_of_mem hw]; omega
      have hne : (σ.1.erase w).Nonempty := by
        rw [← Finset.card_pos, hcard]; omega
      rw [if_pos ⟨⟨hne, hs.mono (by exact_mod_cast Finset.erase_subset _ _)⟩, hcard⟩]
    refine (Finset.sum_congr rfl hT).trans ?_
    exact comb_id σ.1 hs p q hc (ex F a σ) (ex G b σ)
  · rw [if_neg hc, if_neg hc]
    refine (Finset.sum_eq_zero ?_).trans (add_zero 0).symm
    intro w hw
    rw [cup_ex p q F G a b σ _ (Finset.erase_subset _ _)]
    have : (σ.1.erase w).card ≠ p + q + 1 := by
      rw [Finset.card_erase_of_mem hw]; omega
    rw [if_neg (fun h => this h.2)]
    rfl

end C3sec

section C2sec
variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]

lemma chain_lt_iff_dim (hX : IsRegularCellPoset X) {s : Finset X}
    (hs : IsChain (· ≤ ·) (s : Set X)) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    a < b ↔ dim a < dim b := by
  constructor
  · exact fun h => hX.dim_strictMono h
  · intro h
    by_cases e : a = b
    · rw [e] at h; exact absurd h (lt_irrefl _)
    · rcases hs ha hb e with h1 | h1
      · exact lt_of_le_of_ne h1 e
      · have := hX.dim_strictMono.monotone h1; omega

lemma chain_dim_inj (hX : IsRegularCellPoset X) {s : Finset X}
    (hs : IsChain (· ≤ ·) (s : Set X)) {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    (h : dim a = dim b) : a = b := by
  by_contra e
  rcases hs ha hb e with h1 | h1
  · have := hX.dim_strictMono (lt_of_le_of_ne h1 e); omega
  · have := hX.dim_strictMono (lt_of_le_of_ne h1 (Ne.symm e)); omega

lemma card_le_dim (hX : IsRegularCellPoset X) (ρ : SD X) : ρ.1.card ≤ dim (carrier ρ) + 1 := by
  have hsub : ρ.1.image dim ⊆ Finset.range (dim (carrier ρ) + 1) := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hX.dim_strictMono.monotone (le_carrier ρ he)))
  have hcard : (ρ.1.image dim).card = ρ.1.card :=
    Finset.card_image_of_injOn (fun a ha b hb h => chain_dim_inj hX ρ.2.2 ha hb h)
  have := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at this
  exact this

/-- The number of ways to fill the missing dimension of a chain is even. -/
lemma fill_even (hX : IsRegularCellPoset X) (τ : X) (ρ : SD X) (hτ : τ ∈ ρ.1)
    (hρ : carrier ρ ≤ τ) (hk : ρ.1.card = dim τ) :
    Even (Finset.univ.filter
      (fun c : X => c ∉ ρ.1 ∧ c < τ ∧ ∀ e ∈ ρ.1, e ≤ c ∨ c ≤ e)).card := by
  have hle : ∀ e ∈ ρ.1, e ≤ τ := fun e he => (le_carrier ρ he).trans hρ
  have hs := ρ.2.2
  set k := dim τ with hkdef
  have hDsub : ρ.1.image dim ⊆ Finset.range (k + 1) := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hX.dim_strictMono.monotone (hle e he)))
  have hDcard : (ρ.1.image dim).card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => chain_dim_inj hX hs ha hb h)]; exact hk
  obtain ⟨j, hjr, hjD⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (ρ.1.image dim).card < (Finset.range (k + 1)).card by
      rw [hDcard, Finset.card_range]; omega)
  rw [Finset.mem_range] at hjr
  have hkD : k ∈ ρ.1.image dim := Finset.mem_image_of_mem dim hτ
  have hjk : j < k := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjr with h | h
    · exact h
    · exact absurd (h ▸ hkD) hjD
  have hDeq : ∀ i, i < k + 1 → i ≠ j → ∃ e ∈ ρ.1, dim e = i := by
    have hsub2 : ρ.1.image dim ⊆ (Finset.range (k + 1)).erase j := by
      intro i hi
      exact Finset.mem_erase.2 ⟨fun e => hjD (e ▸ hi), hDsub hi⟩
    have heq : ρ.1.image dim = (Finset.range (k + 1)).erase j :=
      Finset.eq_of_subset_of_card_le hsub2 (by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 hjr), Finset.card_range, hDcard]; omega)
    intro i hi hij
    have : i ∈ ρ.1.image dim := by
      rw [heq]; exact Finset.mem_erase.2 ⟨hij, Finset.mem_range.2 hi⟩
    obtain ⟨e, he, hde⟩ := Finset.mem_image.1 this
    exact ⟨e, he, hde⟩
  have hnotj : ∀ e ∈ ρ.1, dim e ≠ j := fun e he h => hjD (h ▸ Finset.mem_image_of_mem dim he)
  obtain ⟨hi, hhi, hdhi⟩ := hDeq (j + 1) (by omega) (by omega)
  have key : ∀ c : X, (c ∉ ρ.1 ∧ c < τ ∧ ∀ e ∈ ρ.1, e ≤ c ∨ c ≤ e) ↔
      (dim c = j ∧ c < hi ∧ ∀ e ∈ ρ.1, dim e < j → e < c) := by
    intro c
    constructor
    · rintro ⟨hcρ, hcτ, hcomp⟩
      have hdc : dim c < k + 1 := by have := hX.dim_strictMono hcτ; omega
      have hdcD : ∀ e ∈ ρ.1, dim e ≠ dim c := by
        intro e he hde
        have hne : e ≠ c := fun h => hcρ (h ▸ he)
        rcases hcomp e he with h1 | h1
        · have := hX.dim_strictMono (lt_of_le_of_ne h1 hne); omega
        · have := hX.dim_strictMono (lt_of_le_of_ne h1 (Ne.symm hne)); omega
      have hdcj : dim c = j := by
        by_contra hne
        obtain ⟨e, he, hde⟩ := hDeq (dim c) hdc hne
        exact hdcD e he hde
      refine ⟨hdcj, ?_, ?_⟩
      · rcases hcomp hi hhi with h1 | h1
        · have := hX.dim_strictMono.monotone h1; omega
        · exact lt_of_le_of_ne h1 (fun h => hcρ (h ▸ hhi))
      · intro e he hde
        rcases hcomp e he with h1 | h1
        · exact lt_of_le_of_ne h1 (fun h => hcρ (h ▸ he))
        · have := hX.dim_strictMono.monotone h1; omega
    · rintro ⟨hdc, hchi, hlow⟩
      refine ⟨fun hc => hnotj c hc hdc, lt_of_lt_of_le hchi (hle hi hhi), ?_⟩
      intro e he
      rcases lt_or_gt_of_ne (hnotj e he) with h1 | h1
      · exact Or.inl (hlow e he h1).le
      · right
        have hhie : hi ≤ e := by
          by_cases e' : hi = e
          · exact e' ▸ le_rfl
          · rcases hs hhi he e' with h2 | h2
            · exact h2
            · have := hX.dim_strictMono (lt_of_le_of_ne h2 (Ne.symm e')); omega
        exact (hchi.trans_le hhie).le
  rw [Finset.filter_congr (fun c _ => key c)]
  by_cases hj0 : j = 0
  · have hset : Finset.univ.filter (fun c : X => dim c = j ∧ c < hi ∧ ∀ e ∈ ρ.1, dim e < j → e < c) =
        Finset.univ.filter (fun c : X => TransvCZAlmostGood.Joined c hi) := by
      apply Finset.filter_congr
      intro c _
      unfold TransvCZAlmostGood.Joined
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, fun e _ he => absurd he (by omega)⟩
    rw [hset, hX.edge_two hi (by omega)]
    exact ⟨1, rfl⟩
  · obtain ⟨lo, hlo, hdlo⟩ := hDeq (j - 1) (by omega) (by omega)
    have hset : Finset.univ.filter (fun c : X => dim c = j ∧ c < hi ∧ ∀ e ∈ ρ.1, dim e < j → e < c) =
        Finset.univ.filter (fun c : X => TransvCZAlmostGood.Joined lo c ∧
          TransvCZAlmostGood.Joined c hi) := by
      apply Finset.filter_congr
      intro c _
      unfold TransvCZAlmostGood.Joined
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h3 lo hlo (by omega), by omega⟩, h2, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨by omega, h3, fun e he hde => ?_⟩
        have helo : e ≤ lo := by
          by_cases e' : e = lo
          · exact e' ▸ le_rfl
          · rcases hs he hlo e' with h5 | h5
            · exact h5
            · have := hX.dim_strictMono (lt_of_le_of_ne h5 (Ne.symm e')); omega
        exact lt_of_le_of_lt helo h1
    rw [hset]
    apply hX.diamond_even lo hi
    · exact (chain_lt_iff_dim hX hs hlo hhi).2 (by omega)
    · omega

lemma even_nsmul_zero {K : Type} [Field K] [CharP K 2] {M : Type} [AddCommGroup M] [Module K M]
    (x : M) {n : ℕ} (hn : Even n) : n • x = 0 := by
  obtain ⟨m, rfl⟩ := hn
  rw [add_nsmul]; exact add_self_eq_zero' (K := K) (m • x)

omit [Fintype X] [CellPoset X] in
lemma carrier_eq_of (ρ : SD X) {τ : X} (hτ : τ ∈ ρ.1) (hle : ∀ e ∈ ρ.1, e ≤ τ) :
    carrier ρ = τ :=
  le_antisymm (hle _ (carrier_mem ρ)) (le_carrier ρ hτ)

omit [Fintype X] [CellPoset X] in
lemma insert_face (ρ : SD X) {c : X} (hc : ∀ e ∈ ρ.1, e ≤ c ∨ c ≤ e) :
    insert c ρ.1 ∈ (sdOSC X).faces := by
  show (insert c ρ.1).Nonempty ∧ IsChain (· ≤ ·) ((insert c ρ.1 : Finset X) : Set X)
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact (hc b hb).symm
  · exact hc a ha
  · exact ρ.2.2 ha hb hab

/-- The chains `ρ'` counted in the coboundary of a subdivided cochain. -/
noncomputable def PP (τ : X) (ρ ρ' : SD X) : Prop :=
  carrier ρ' = τ ∧ dim ρ' = dim τ ∧ TransvCZAlmostGood.Joined ρ ρ'

lemma countA (τ : X) (ρ : SD X) (hτ : τ ∉ ρ.1) (hρ : carrier ρ ≤ τ) :
    (Finset.univ.filter (PP τ ρ)).card = if ρ.1.card = dim τ then 1 else 0 := by
  have hle : ∀ e ∈ ρ.1, e ≤ τ := fun e he => (le_carrier ρ he).trans hρ
  have hface : insert τ ρ.1 ∈ (sdOSC X).faces := insert_face ρ (fun e he => Or.inl (hle e he))
  have hmem : ∀ ρ' : SD X, PP τ ρ ρ' ↔
      (ρ' = (⟨insert τ ρ.1, hface⟩ : SD X) ∧ ρ.1.card = dim τ) := by
    intro ρ'
    unfold PP
    rw [joined_sd_iff, sd_dim]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hτ' : τ ∈ ρ'.1 := h1 ▸ carrier_mem ρ'
      have hsub : insert τ ρ.1 ⊆ ρ'.1 := Finset.insert_subset hτ' h3.1
      have heq : insert τ ρ.1 = ρ'.1 := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_insert_of_notMem hτ, h4])
      refine ⟨Subtype.ext heq.symm, ?_⟩
      omega
    · rintro ⟨rfl, h⟩
      have hcard : (insert τ ρ.1).card = ρ.1.card + 1 := Finset.card_insert_of_notMem hτ
      refine ⟨carrier_eq_of _ (Finset.mem_insert_self _ _) (fun e he => ?_), ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.1 he with rfl | he
        · exact le_rfl
        · exact hle e he
      · show (insert τ ρ.1).card - 1 = dim τ
        omega
      · exact Finset.ssubset_insert hτ
      · exact hcard
  rw [Finset.filter_congr (fun ρ' _ => hmem ρ')]
  by_cases hk : ρ.1.card = dim τ
  · rw [if_pos hk]
    apply Finset.card_eq_one.2
    refine ⟨⟨insert τ ρ.1, hface⟩, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hk⟩
    · intro x hx; exact (Finset.mem_filter.1 hx).2.1
  · rw [if_neg hk]
    apply Finset.card_eq_zero.2
    apply Finset.filter_eq_empty_iff.2
    intro x _ hx; exact hk hx.2

lemma card_fill (τ : X) (ρ : SD X) (hτ : τ ∈ ρ.1) (hρ : carrier ρ ≤ τ) (hk : ρ.1.card = dim τ) :
    (Finset.univ.filter (fun c : X => c ∉ ρ.1 ∧ c < τ ∧ ∀ e ∈ ρ.1, e ≤ c ∨ c ≤ e)).card =
      (Finset.univ.filter (PP τ ρ)).card := by
  have hle : ∀ e ∈ ρ.1, e ≤ τ := fun e he => (le_carrier ρ he).trans hρ
  apply Finset.card_bij (β := SD X)
    (fun c hc => (⟨insert c ρ.1, insert_face ρ (Finset.mem_filter.1 hc).2.2.2⟩ : SD X))
  · intro c hc
    obtain ⟨-, hcρ, hcτ, hcomp⟩ := Finset.mem_filter.1 hc
    have hP : PP τ ρ ⟨insert c ρ.1, insert_face ρ hcomp⟩ := by
      unfold PP
      refine ⟨?_, ?_, ?_⟩
      · apply carrier_eq_of _ (Finset.mem_insert_of_mem hτ)
        intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · exact hcτ.le
        · exact hle e he
      · show (insert c ρ.1).card - 1 = dim τ
        rw [Finset.card_insert_of_notMem hcρ]; omega
      · exact (joined_sd_iff _ _).2 ⟨Finset.ssubset_insert hcρ, Finset.card_insert_of_notMem hcρ⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩
  · intro c₁ hc₁ c₂ hc₂ h
    have h' : insert c₁ ρ.1 = insert c₂ ρ.1 := congrArg Subtype.val h
    have hm : c₁ ∈ insert c₂ ρ.1 := h' ▸ Finset.mem_insert_self c₁ ρ.1
    rcases Finset.mem_insert.1 hm with h1 | h1
    · exact h1
    · exact absurd h1 (Finset.mem_filter.1 hc₁).2.1
  · intro ρ' hρ'
    have hP : PP τ ρ ρ' := (Finset.mem_filter.1 hρ').2
    obtain ⟨h1, h2, h3⟩ := hP
    have h3' := (joined_sd_iff ρ ρ').1 h3
    obtain ⟨c, hcρ', hcρ⟩ := Finset.exists_of_ssubset h3'.1
    have hcard' : ρ'.1.card = ρ.1.card + 1 := h3'.2
    have hins : insert c ρ.1 = ρ'.1 := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hcρ' h3'.1.subset) (by rw [Finset.card_insert_of_notMem hcρ]; omega)
    have hcτ : c < τ := by
      refine lt_of_le_of_ne ((le_carrier ρ' hcρ').trans_eq h1) ?_
      intro hc; rw [hc] at hcρ; exact hcρ hτ
    have hcomp : ∀ e ∈ ρ.1, e ≤ c ∨ c ≤ e := by
      intro e he
      by_cases hec : e = c
      · exact Or.inl (le_of_eq hec)
      · exact ρ'.2.2 (h3'.1.subset he) hcρ' hec
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcρ, hcτ, hcomp⟩, Subtype.ext hins⟩

lemma countB (hX : IsRegularCellPoset X) (τ : X) (ρ : SD X) (hτ : τ ∈ ρ.1) (hρ : carrier ρ ≤ τ) :
    Even (Finset.univ.filter (PP τ ρ)).card := by
  by_cases hk : ρ.1.card = dim τ
  · rw [← card_fill τ ρ hτ hρ hk]
    exact fill_even hX τ ρ hτ hρ hk
  · have h0 : Finset.univ.filter (PP τ ρ) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      rintro ρ' - ⟨-, h2, h3⟩
      have h3' := (joined_sd_iff ρ ρ').1 h3
      rw [sd_dim] at h2
      omega
    rw [h0, Finset.card_empty]; exact ⟨0, rfl⟩

lemma C2 (hX : IsRegularCellPoset X) {K : Type} [Field K] [CharP K 2] (F : PSheaf K X)
    (γ : Cochain (sdSheaf F)) :
    coboundary F (sheafSubdivCo F γ) = sheafSubdivCo F (coboundary (sdSheaf F) γ) := by
  funext τ
  let T : SD X → F.obj τ := fun ρ => if h : carrier ρ ≤ τ then F.map h (γ ρ) else 0
  have hL : coboundary F (sheafSubdivCo F γ) τ = ∑ ρ : SD X,
      if (TransvCZAlmostGood.Joined (carrier ρ) τ ∧ dim ρ = dim (carrier ρ)) then T ρ else 0 := by
    rw [cob_apply]
    have e1 : ∀ σ : X, (if h : TransvCZAlmostGood.Joined σ τ then
        F.map h.1.le (sheafSubdivCo F γ σ) else 0) =
        ∑ ρ : SD X, if (TransvCZAlmostGood.Joined σ τ ∧ carrier ρ = σ ∧ dim ρ = dim σ)
          then T ρ else 0 := by
      intro σ
      by_cases h : TransvCZAlmostGood.Joined σ τ
      · rw [dif_pos h, SSco, map_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        by_cases h' : carrier ρ = σ ∧ dim ρ = dim σ
        · rw [dif_pos h', if_pos ⟨h, h'⟩]
          have hle : carrier ρ ≤ τ := h'.1.trans_le h.1.le
          have hT : T ρ = F.map hle (γ ρ) := dif_pos hle
          exact (map_map F (le_of_eq h'.1) h.1.le (γ ρ)).trans hT.symm
        · rw [dif_neg h', map_zero, if_neg (fun hh => h' hh.2)]
      · rw [dif_neg h]
        symm
        apply Finset.sum_eq_zero
        intro ρ _
        rw [if_neg (fun hh => h hh.1)]
    rw [Finset.sum_congr rfl (fun σ _ => e1 σ), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Finset.sum_eq_single (carrier ρ)]
    · exact if_congr ⟨fun hh => ⟨hh.1, hh.2.2⟩, fun hh => ⟨hh.1, rfl, hh.2⟩⟩ rfl rfl
    · intro b _ hb; rw [if_neg (fun hh => hb hh.2.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : sheafSubdivCo F (coboundary (sdSheaf F) γ) τ = ∑ ρ : SD X,
      (Finset.univ.filter (PP τ ρ)).card • T ρ := by
    rw [SSco]
    have e2 : ∀ ρ' : SD X, (if h : carrier ρ' = τ ∧ dim ρ' = dim τ then
        F.map (le_of_eq h.1) (coboundary (sdSheaf F) γ ρ') else 0) =
        ∑ ρ : SD X, if PP τ ρ ρ' then T ρ else 0 := by
      intro ρ'
      by_cases h : carrier ρ' = τ ∧ dim ρ' = dim τ
      · rw [dif_pos h, cob_apply]
        erw [map_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        by_cases h' : TransvCZAlmostGood.Joined ρ ρ'
        · rw [dif_pos h', if_pos (show PP τ ρ ρ' from ⟨h.1, h.2, h'⟩)]
          have hle : carrier ρ ≤ τ := (carrier_monotone h'.1.le).trans_eq h.1
          have hT : T ρ = F.map hle (γ ρ) := dif_pos hle
          exact (map_map F (carrier_monotone h'.1.le) (le_of_eq h.1) (γ ρ)).trans hT.symm
        · have hn : ¬ PP τ ρ ρ' := fun hh => h'
            (show carrier ρ' = τ ∧ dim ρ' = dim τ ∧ TransvCZAlmostGood.Joined ρ ρ' from hh).2.2
          rw [dif_neg h', if_neg hn]
          exact map_zero _
      · rw [dif_neg h]; symm; apply Finset.sum_eq_zero; intro ρ _
        have hn : ¬ PP τ ρ ρ' := fun hh => h
          ⟨(show carrier ρ' = τ ∧ dim ρ' = dim τ ∧ TransvCZAlmostGood.Joined ρ ρ' from hh).1,
           (show carrier ρ' = τ ∧ dim ρ' = dim τ ∧ TransvCZAlmostGood.Joined ρ ρ' from hh).2.1⟩
        rw [if_neg hn]
    rw [Finset.sum_congr rfl (fun ρ' _ => e2 ρ'), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [← Finset.sum_filter, Finset.sum_const]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hρ : carrier ρ ≤ τ
  · by_cases hτ : τ ∈ ρ.1
    · have hc : carrier ρ = τ := le_antisymm hρ (le_carrier ρ hτ)
      have hncond : ¬ (TransvCZAlmostGood.Joined (carrier ρ) τ ∧ dim ρ = dim (carrier ρ)) := by
        rintro ⟨⟨hlt, _⟩, _⟩
        rw [hc] at hlt
        exact lt_irrefl τ hlt
      rw [if_neg hncond]
      exact (even_nsmul_zero (K := K) (T ρ) (countB hX τ ρ hτ hρ)).symm
    · rw [countA τ ρ hτ hρ]
      have hne : carrier ρ ≠ τ := fun h => hτ (by rw [← h]; exact carrier_mem ρ)
      have hlt : carrier ρ < τ := lt_of_le_of_ne hρ hne
      have hd := hX.dim_strictMono hlt
      have hcd := card_le_dim hX ρ
      have hpos := card_pos_sd ρ
      by_cases hk : ρ.1.card = dim τ
      · have hcond : TransvCZAlmostGood.Joined (carrier ρ) τ ∧ dim ρ = dim (carrier ρ) := by
          refine ⟨⟨hlt, by omega⟩, ?_⟩
          rw [sd_dim]; omega
        rw [if_pos hk, if_pos hcond]
        exact (one_nsmul (T ρ)).symm
      · have hncond : ¬ (TransvCZAlmostGood.Joined (carrier ρ) τ ∧ dim ρ = dim (carrier ρ)) := by
          rintro ⟨⟨_, h1⟩, h2⟩
          rw [sd_dim] at h2
          omega
        rw [if_neg hk, if_neg hncond]
        exact (zero_nsmul (T ρ)).symm
  · have hT : T ρ = 0 := dif_neg hρ
    rw [hT, ite_self]
    exact (nsmul_zero _).symm

end C2sec


section Final
variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X] {K : Type} [Field K]

lemma P4 (A : (SD X → K) →ₗ[K] (X → K)) (p q : ℕ) (F G : PSheaf K X) (α : Cochain F)
    (β : Cochain G) (x : Chain (F.tensor G)) :
    pairing G β (cellCap A p q F G α x) = pairing (F.tensor G) (cellCup A p q F G α β) x := by
  unfold cellCap cellCup
  rw [← pair_A, P3]
  exact pair_S (F.tensor G) _ x

lemma cup_leibniz (hX : IsRegularCellPoset X) [CharP K 2] {A : (SD X → K) →ₗ[K] (X → K)}
    (hA : IsApproxInverse A) (F G : PSheaf K X) (p q : ℕ) (α : Cochain F) (β : Cochain G) :
    coboundary (F.tensor G) (cellCup A p q F G α β) =
      cellCup A (p + 1) q F G (coboundary F α) β + cellCup A p (q + 1) F G α (coboundary G β) := by
  unfold cellCup
  refine (C2 hX (F.tensor G) (simpCup (sdOSC X) p q (sdSheaf F) (sdSheaf G)
    (sheafApproxCo A F α) (sheafApproxCo A G β))).trans ?_
  refine (congrArg (sheafSubdivCo (F.tensor G))
    (C3 p q F G (sheafApproxCo A F α) (sheafApproxCo A G β))).trans ?_
  rw [C1 hA F α, C1 hA G β]
  exact map_add (sheafSubdivCo (F.tensor G)) _ _

lemma cap_leibniz (hX : IsRegularCellPoset X) [CharP K 2] {A : (SD X → K) →ₗ[K] (X → K)}
    (hA : IsApproxInverse A) (F G : PSheaf K X) (p q : ℕ) (α : Cochain F)
    (x : Chain (F.tensor G)) :
    boundary G (cellCap A p (q + 1) F G α x) =
      cellCap A (p + 1) q F G (coboundary F α) x +
        cellCap A p q F G α (boundary (F.tensor G) x) := by
  apply nondeg
  intro β
  have h1 : pairing G β (boundary G (cellCap A p (q + 1) F G α x)) =
      pairing (F.tensor G) (cellCup A p (q + 1) F G α (coboundary G β)) x := by
    rw [adj, P4]
  have h2 : pairing G β (cellCap A (p + 1) q F G (coboundary F α) x +
        cellCap A p q F G α (boundary (F.tensor G) x)) =
      pairing (F.tensor G) (cellCup A (p + 1) q F G (coboundary F α) β +
        coboundary (F.tensor G) (cellCup A p q F G α β)) x := by
    rw [pairing_add, P4, P4, adj, pairing_add_left]
  rw [h1, h2, cup_leibniz hX hA F G p q α β, ← add_assoc,
    add_self_eq_zero' (K := K) (cellCup A (p + 1) q F G (coboundary F α) β), zero_add]

end Final

end P2M_2f9fa024

theorem solution {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) {K : Type} [Field K] [Fintype K] [CharP K 2]
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) (F G : PSheaf K X) (p q : ℕ) :
    (∀ (α : Cochain F) (β : Cochain G), IsDeg p α → IsDeg q β →
      coboundary (F.tensor G) (cellCup A p q F G α β) =
        cellCup A (p + 1) q F G (coboundary F α) β + cellCup A p (q + 1) F G α (coboundary G β)) ∧
    ∀ (α : Cochain F) (x : Chain (F.tensor G)), IsDeg p α → IsChainDeg (p + q + 1) x →
      boundary G (cellCap A p (q + 1) F G α x) =
        cellCap A (p + 1) q F G (coboundary F α) x +
          cellCap A p q F G α (boundary (F.tensor G) x) :=
  ⟨fun α β _ _ => P2M_2f9fa024.cup_leibniz hX hA F G p q α β,
   fun α x _ _ => P2M_2f9fa024.cap_leibniz hX hA F G p q α x⟩
