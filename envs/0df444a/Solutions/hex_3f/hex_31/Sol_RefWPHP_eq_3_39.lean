-- Prove2me | solution 1 for RefWPHP.eq_3_39
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:21:59.632278+00:00
-- url     : https://prove2.me/submissions/a86e21ab-dc38-42b9-9ecf-9cdec2d442a3

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

theorem isPK_snoc {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)} {Γ : Cedent V}
    (h : IsPKDerivation d Φ ρ) (hs : PKStep Φ ρ Γ) (hd : ∀ φ ∈ Γ, depth φ ≤ d) :
    IsPKDerivation d Φ (ρ ++ [Γ]) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := h i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hi' : i = ρ.length := by
      simp at hi; omega
    subst hi'
    simp
    exact ⟨hs, hd⟩

theorem isPK_nil {V : Type} (d : ℕ) (Φ : Set (Cedent V)) : IsPKDerivation d Φ [] := by
  intro i hi; simp at hi

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

theorem depth_lit_pos {V : Type} (v : V) : depth (pos v) = 0 := by simp [depth]
theorem depth_lit_neg {V : Type} (v : V) : depth (neg v) = 0 := by simp [depth]

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Size
open PKFormula RefWPHP.Dev.Basic

theorem size_or {V : Type} (l : List (PKFormula V)) : size (or l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

theorem size_and {V : Type} (l : List (PKFormula V)) : size (and l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

def csize {V : Type} (Γ : Cedent V) : ℕ := (Γ.map size).sum

theorem derivSize_append {V : Type} (ρ E : List (Cedent V)) :
    derivSize (ρ ++ E) = derivSize ρ + derivSize E := by
  simp [derivSize]

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Form
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

theorem ind {V : Type} {P : PKFormula V → Prop} (hpos : ∀ v, P (pos v)) (hneg : ∀ v, P (neg v))
    (hand : ∀ l, (∀ ψ ∈ l, P ψ) → P (and l)) (hor : ∀ l, (∀ ψ ∈ l, P ψ) → P (or l)) :
    ∀ φ, P φ := by
  intro φ
  induction φ using PKFormula.rec (motive_2 := fun l => ∀ ψ ∈ l, P ψ) with
  | pos v => exact hpos v
  | neg v => exact hneg v
  | and l ih => exact hand l ih
  | or l ih => exact hor l ih
  | nil => rename_i ψ h; simp at h
  | cons a l iha ihl =>
    rename_i ψ h
    rcases List.mem_cons.1 h with rfl | h
    · exact iha
    · exact ihl ψ h

variable {V W : Type}

theorem dual_and (l : List (PKFormula V)) : dual (and l) = or (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_or (l : List (PKFormula V)) : dual (or l) = and (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_pos (v : V) : dual (pos v : PKFormula V) = neg v := by simp [dual]
theorem dual_neg (v : V) : dual (neg v : PKFormula V) = pos v := by simp [dual]

theorem subst_and (σ : V → PKFormula W) (l : List (PKFormula V)) :
    subst σ (and l) = and (l.map (subst σ)) := by simp [subst, List.attach_map_val]
theorem subst_or (σ : V → PKFormula W) (l : List (PKFormula V)) :
    subst σ (or l) = or (l.map (subst σ)) := by simp [subst, List.attach_map_val]
theorem subst_pos (σ : V → PKFormula W) (v : V) : subst σ (pos v) = σ v := by simp [subst]
theorem subst_neg (σ : V → PKFormula W) (v : V) : subst σ (neg v) = dual (σ v) := by simp [subst]

theorem dual_dual (φ : PKFormula V) : dual (dual φ) = φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, dual_neg]
  | hneg v => simp [dual_pos, dual_neg]
  | hand l ih =>
    rw [dual_and, dual_or]
    congr 1
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, dual_and]
    congr 1
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a ha => ih a ha

theorem depth_and (l : List (PKFormula V)) : depth (and l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]
theorem depth_or (l : List (PKFormula V)) : depth (or l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]

theorem depth_dual (φ : PKFormula V) : depth (dual φ) = depth φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, depth_lit_pos, depth_lit_neg]
  | hneg v => simp [dual_neg, depth_lit_pos, depth_lit_neg]
  | hand l ih =>
    rw [dual_and, depth_or, depth_and]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, depth_and, depth_or]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha

theorem size_dual (φ : PKFormula V) : size (dual φ) = size φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, size]
  | hneg v => simp [dual_neg, size]
  | hand l ih =>
    rw [dual_and, size_or, size_and]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, size_and, size_or]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha

theorem subst_dual (σ : V → PKFormula W) (φ : PKFormula V) :
    subst σ (dual φ) = dual (subst σ φ) := by
  induction φ using ind with
  | hpos v => simp [dual_pos, subst_neg, subst_pos]
  | hneg v => simp [dual_neg, subst_neg, subst_pos, dual_dual]
  | hand l ih =>
    rw [dual_and, subst_or, subst_and, dual_and]
    congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, subst_and, subst_or, dual_or]
    congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha


theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem depth_and_le (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (and l) ≤ d + 1 := by
  rw [depth_and]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

theorem depth_or_le' (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (or l) ≤ d + 1 := by
  rw [depth_or]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

theorem depth_lt_and {l : List (PKFormula V)} {ψ : PKFormula V} (h : ψ ∈ l) :
    depth ψ + 1 ≤ depth (and l) := by
  rw [depth_and]
  have := le_foldr_max (l := l.map depth) (x := depth ψ) (List.mem_map.2 ⟨ψ, h, rfl⟩)
  omega

theorem depth_lt_or {l : List (PKFormula V)} {ψ : PKFormula V} (h : ψ ∈ l) :
    depth ψ + 1 ≤ depth (or l) := by
  rw [depth_or]
  have := le_foldr_max (l := l.map depth) (x := depth ψ) (List.mem_map.2 ⟨ψ, h, rfl⟩)
  omega

theorem depth_subst (σ : V → PKFormula W) (hσ : ∀ x, depth (σ x) ≤ 2) (φ : PKFormula V) :
    depth (subst σ φ) ≤ depth φ + 2 := by
  induction φ using ind with
  | hpos v => rw [subst_pos]; have := hσ v; simp [depth_lit_pos]; omega
  | hneg v => rw [subst_neg, depth_dual]; have := hσ v; simp [depth_lit_neg]; omega
  | hand l ih =>
    rw [subst_and]
    have := depth_and_le (l.map (subst σ)) (depth (and l) + 1) (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
      have := ih a ha; have := depth_lt_and ha; omega)
    omega
  | hor l ih =>
    rw [subst_or]
    have := depth_or_le' (l.map (subst σ)) (depth (or l) + 1) (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
      have := ih a ha; have := depth_lt_or ha; omega)
    omega

theorem size_subst (σ : V → PKFormula W) (S : ℕ) (hσ : ∀ x, size (σ x) ≤ S) (φ : PKFormula V) :
    size (subst σ φ) ≤ (S + 1) * size φ := by
  induction φ using ind with
  | hpos v => rw [subst_pos]; have := hσ v; simp [size]; omega
  | hneg v => rw [subst_neg, size_dual]; have := hσ v; simp [size]; omega
  | hand l ih =>
    rw [subst_and, size_and, size_and]
    have h1 : ((l.map (subst σ)).map size).sum ≤ (S + 1) * (l.map size).sum := by
      rw [List.map_map]
      calc ((l.map ((size) ∘ subst σ))).sum ≤ (l.map fun x => (S + 1) * size x).sum :=
            List.sum_le_sum (fun x hx => ih x hx)
        _ = (S + 1) * (l.map size).sum := by rw [List.sum_map_mul_left]
    nlinarith
  | hor l ih =>
    rw [subst_or, size_or, size_or]
    have h1 : ((l.map (subst σ)).map size).sum ≤ (S + 1) * (l.map size).sum := by
      rw [List.map_map]
      calc ((l.map ((size) ∘ subst σ))).sum ≤ (l.map fun x => (S + 1) * size x).sum :=
            List.sum_le_sum (fun x hx => ih x hx)
        _ = (S + 1) * (l.map size).sum := by rw [List.sum_map_mul_left]
    nlinarith

end RefWPHP.Dev.Form
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Gadget
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form

variable {V : Type}

theorem step_mono {Φ Φ' : Set (Cedent V)} {prev prev' : List (Cedent V)} {Γ : Cedent V}
    (h : PKStep Φ prev Γ) (hp : prev ⊆ prev') (hΦ : Φ ⊆ Φ') : PKStep Φ' prev' Γ := by
  cases h with
  | hyp Γ h => exact PKStep.hyp Γ (hΦ h)
  | lem v => exact PKStep.lem v
  | andI φs Γ h => exact PKStep.andI φs Γ fun φ hφ => hp (h φ hφ)
  | orI φs Γ h => exact PKStep.orI φs Γ (hp h)
  | weak Γ' _ h hs => exact PKStep.weak Γ' _ (hp h) hs
  | cut1 φ Γ h1 h2 => exact PKStep.cut1 φ Γ (hp h1) (hp h2)
  | cutAnd φs Γ h1 h2 => exact PKStep.cutAnd φs Γ (hp h1) (hp h2)

theorem isPK_append {Φ Φ' : Set (Cedent V)} {d : ℕ} {ρ G : List (Cedent V)}
    (hρ : IsPKDerivation d Φ ρ) (hG : IsPKDerivation d Φ' G) (hΦ : Φ' ⊆ Φ) :
    IsPKDerivation d Φ (ρ ++ G) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := hρ i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hj : i - ρ.length < G.length := by simp at hi; omega
    have := hG (i - ρ.length) hj
    have e1 : (ρ ++ G).take i = ρ ++ G.take (i - ρ.length) := by
      rw [List.take_append]; simp [show ρ.length ≤ i by omega]
    have e2 : (ρ ++ G)[i]'hi = G[i - ρ.length]'hj := by
      rw [List.getElem_append_right (by omega)]
    rw [e1, e2]
    exact ⟨step_mono this.1 (fun x hx => by simp [hx]) hΦ, this.2⟩

theorem size_pos (φ : PKFormula V) : 1 ≤ size φ := by
  cases φ <;> simp [size, size_and, size_or]

/-- from a cedent contained in `a :: M`, three lines give `[a, ⋁M]`. -/
theorem to_or {Φ : Set (Cedent V)} {δ : ℕ} (a : PKFormula V) (M : List (PKFormula V))
    (ρ : List (Cedent V)) (hρ : IsPKDerivation δ Φ ρ) (Γ0 : Cedent V) (hm : Γ0 ∈ ρ)
    (hs : Γ0 ⊆ a :: M) (ha : depth a ≤ δ) (hM : ∀ x ∈ M, depth x ≤ δ)
    (hor : depth (or M) ≤ δ) :
    ∃ E : List (Cedent V), IsPKDerivation δ Φ (ρ ++ E) ∧ [a, or M] ∈ ρ ++ E ∧
      derivSize E ≤ 3 * (2 + size a + csize M) := by
  have d1 := isPK_snoc hρ (PKStep.weak Γ0 ([a] ++ M) hm (by
    intro x hx; have := hs hx; simp at this ⊢; tauto)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | h
    · exact ha
    · exact hM φ h)
  have d2 := isPK_snoc d1 (PKStep.orI M [a] (by simp)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl
    · exact hor
    · exact ha)
  have d3 := isPK_snoc d2 (PKStep.weak [or M, a] [a, or M] (by simp) (by
    intro x hx; simp at hx ⊢; tauto)) (by
    intro φ hφ; simp at hφ; rcases hφ with rfl | rfl
    · exact ha
    · exact hor)
  refine ⟨[[a] ++ M, [or M, a], [a, or M]], by simpa [List.append_assoc] using d3, by simp, ?_⟩
  have := size_or M
  simp only [derivSize, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.map_append,
    List.sum_append, size_or, csize]
  omega

theorem fold_to_or {Φ : Set (Cedent V)} {δ : ℕ} (f : PKFormula V → PKFormula V)
    (M : List (PKFormula V)) (B : ℕ) (hM : ∀ x ∈ M, depth x ≤ δ) (hor : depth (or M) ≤ δ)
    (hB : csize M ≤ B) :
    ∀ (l : List (PKFormula V)) (ρ : List (Cedent V)), IsPKDerivation δ Φ ρ →
      (∀ ψ ∈ l, depth (f ψ) ≤ δ ∧ size (f ψ) ≤ B ∧ ∃ Γ0 ∈ ρ, Γ0 ⊆ f ψ :: M) →
      ∃ E : List (Cedent V), IsPKDerivation δ Φ (ρ ++ E) ∧ (∀ ψ ∈ l, [f ψ, or M] ∈ ρ ++ E) ∧
        derivSize E ≤ l.length * (3 * (2 + B + B)) := by
  intro l
  induction l with
  | nil => intro ρ hρ _; exact ⟨[], by simpa using hρ, by simp, by simp [derivSize]⟩
  | cons a t ih =>
    intro ρ hρ h
    obtain ⟨hda, hsa, Γ0, hΓ0, hs⟩ := h a (by simp)
    obtain ⟨E1, hd1, hm1, hs1⟩ := to_or (f a) M ρ hρ Γ0 hΓ0 hs hda hM hor
    obtain ⟨E2, hd2, hm2, hs2⟩ := ih (ρ ++ E1) hd1 (by
      intro ψ hψ
      obtain ⟨h1, h2, Γ1, hΓ1, hs1'⟩ := h ψ (by simp [hψ])
      exact ⟨h1, h2, Γ1, by simp [hΓ1], hs1'⟩)
    refine ⟨E1 ++ E2, by simpa [List.append_assoc] using hd2, ?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | h'
      · simp only [List.mem_append] at hm1 ⊢; tauto
      · simpa [List.append_assoc] using hm2 ψ h'
    · rw [derivSize_append]
      simp only [List.length_cons]
      have : 3 * (2 + size (f a) + csize M) ≤ 3 * (2 + B + B) := by omega
      nlinarith

theorem list_gadget {P : PKFormula V → Prop} (δ : ℕ) :
    ∀ (l : List (PKFormula V)), (∀ ψ ∈ l, P ψ) →
      (∀ ψ ∈ l, P ψ → ∃ G : List (Cedent V), IsPKDerivation δ ∅ G ∧ [ψ, dual ψ] ∈ G ∧
        derivSize G ≤ 20 * size ψ ^ 3) →
      ∃ G : List (Cedent V), IsPKDerivation δ ∅ G ∧ (∀ ψ ∈ l, [ψ, dual ψ] ∈ G) ∧
        derivSize G ≤ (l.map fun ψ => 20 * size ψ ^ 3).sum := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[], isPK_nil _ _, by simp, by simp [derivSize]⟩
  | cons a t ih =>
    intro hP hg
    obtain ⟨Ga, hGa, hma, hsa⟩ := hg a (by simp) (hP a (by simp))
    obtain ⟨Gt, hGt, hmt, hst⟩ := ih (fun ψ hψ => hP ψ (by simp [hψ]))
      (fun ψ hψ hPψ => hg ψ (by simp [hψ]) hPψ)
    refine ⟨Ga ++ Gt, isPK_append hGa hGt (fun x hx => hx), ?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | h
      · simp [hma]
      · simp [hmt ψ h]
    · rw [derivSize_append]; simp; omega


theorem sum_cubes (l : List (PKFormula V)) :
    (l.map fun ψ => size ψ ^ 3).sum ≤ ((l.map size).sum) ^ 3 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    set x := size a
    set S := (t.map size).sum
    have : (t.map fun ψ => size ψ ^ 3).sum ≤ S ^ 3 := ih
    nlinarith [Nat.zero_le x, Nat.zero_le S, Nat.zero_le (x * S), Nat.zero_le (x * x * S),
      Nat.zero_le (x * S * S)]

theorem len_le_sum (l : List (PKFormula V)) : l.length ≤ (l.map size).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := size_pos a; omega

theorem mem_size_le (l : List (PKFormula V)) {ψ : PKFormula V} (h : ψ ∈ l) :
    size ψ ≤ (l.map size).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨ψ, h, rfl⟩)

theorem csize_dual_map (l : List (PKFormula V)) : csize (l.map dual) = (l.map size).sum := by
  simp only [csize, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => size_dual a

theorem lem_gadget (φ : PKFormula V) : ∀ δ, depth φ ≤ δ →
    ∃ G : List (Cedent V), IsPKDerivation δ ∅ G ∧ [φ, dual φ] ∈ G ∧
      derivSize G ≤ 20 * size φ ^ 3 := by
  induction φ using ind with
  | hpos v =>
    intro δ hd
    refine ⟨[[pos v, neg v]], ?_, by simp [dual_pos], ?_⟩
    · have := isPK_snoc (isPK_nil δ ∅) (PKStep.lem v) (by simp [depth])
      simpa using this
    · simp [derivSize, size]
  | hneg v =>
    intro δ hd
    refine ⟨[[pos v, neg v], [neg v, pos v]], ?_, by simp [dual_neg], ?_⟩
    · have d1 := isPK_snoc (isPK_nil δ ∅) (PKStep.lem v) (by simp [depth])
      have d2 := isPK_snoc d1 (PKStep.weak [pos v, neg v] [neg v, pos v] (by simp) (by
        intro x hx; simp at hx ⊢; tauto)) (by simp [depth])
      simpa using d2
    · simp [derivSize, size]
  | hand l ih =>
    intro δ hd
    have hSz : size (and l) = (l.map size).sum + 1 := size_and l
    set SS := (l.map size).sum with hSS
    have hdor : depth (or (l.map dual)) ≤ δ := by
      rw [← dual_and, depth_dual]; exact hd
    have hM : ∀ x ∈ l.map dual, depth x ≤ δ := by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
      rw [depth_dual]; have := depth_lt_and ha; omega
    obtain ⟨Gl, hGl, hmGl, hsGl⟩ := list_gadget (P := fun ψ => ∀ δ, depth ψ ≤ δ →
        ∃ G : List (Cedent V), IsPKDerivation δ ∅ G ∧ [ψ, dual ψ] ∈ G ∧ derivSize G ≤ 20 * size ψ ^ 3)
      δ l ih (fun ψ hψ hP => hP δ (by have := depth_lt_and hψ; omega))
    obtain ⟨E, hE, hmE, hsE⟩ := fold_to_or (Φ := (∅ : Set (Cedent V))) (δ := δ) id (l.map dual) SS
      hM hdor (by rw [csize_dual_map]) l Gl hGl (by
        intro ψ hψ
        refine ⟨by have := depth_lt_and hψ; simp only [id]; omega, mem_size_le l hψ,
          [ψ, dual ψ], hmGl ψ hψ, ?_⟩
        intro x hx; simp at hx ⊢; rcases hx with rfl | rfl
        · simp
        · exact Or.inr ⟨ψ, hψ, rfl⟩)
    have hlast := isPK_snoc hE (PKStep.andI l [or (l.map dual)] (by
      intro ψ hψ; have := hmE ψ hψ; simpa using this)) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hd
      · exact hdor)
    refine ⟨Gl ++ E ++ [[and l, or (l.map dual)]], by simpa [List.append_assoc] using hlast,
      by rw [dual_and]; simp, ?_⟩
    simp only [derivSize_append]
    have e1 : derivSize [[and l, or (l.map dual)]] = 1 + (size (and l) + size (or (l.map dual))) := by
      simp [derivSize]
    have e2 : size (or (l.map dual)) = SS + 1 := by
      have := csize_dual_map l; unfold csize at this; rw [size_or, this]
    have hc := sum_cubes l
    have hlen := len_le_sum l
    try rw [← hSS] at hc
    try rw [← hSS] at hlen
    have h1 : (l.map fun ψ => 20 * size ψ ^ 3).sum = 20 * (l.map fun ψ => size ψ ^ 3).sum := by
      rw [List.sum_map_mul_left]
    have h2 : l.length * (3 * (2 + SS + SS)) ≤ SS * (3 * (2 + SS + SS)) :=
      Nat.mul_le_mul_right _ hlen
    rw [hSz]
    nlinarith [Nat.zero_le SS, Nat.zero_le (SS * SS), Nat.zero_le (SS * SS * SS)]
  | hor l ih =>
    intro δ hd
    have hSz : size (or l) = (l.map size).sum + 1 := size_or l
    set SS := (l.map size).sum with hSS
    have hdand : depth (and (l.map dual)) ≤ δ := by
      rw [← dual_or, depth_dual]; exact hd
    have hl : ∀ x ∈ l, depth x ≤ δ := by
      intro x hx; have := depth_lt_or hx; omega
    obtain ⟨Gl, hGl, hmGl, hsGl⟩ := list_gadget (P := fun ψ => ∀ δ, depth ψ ≤ δ →
        ∃ G : List (Cedent V), IsPKDerivation δ ∅ G ∧ [ψ, dual ψ] ∈ G ∧ derivSize G ≤ 20 * size ψ ^ 3)
      δ l ih (fun ψ hψ hP => hP δ (hl ψ hψ))
    obtain ⟨E, hE, hmE, hsE⟩ := fold_to_or (Φ := (∅ : Set (Cedent V))) (δ := δ) dual l SS
      hl hd (by simp only [csize]; exact le_refl _) l Gl hGl (by
        intro ψ hψ
        refine ⟨by rw [depth_dual]; exact hl ψ hψ, by rw [size_dual]; exact mem_size_le l hψ,
          [ψ, dual ψ], hmGl ψ hψ, ?_⟩
        intro x hx; simp at hx ⊢; rcases hx with rfl | rfl
        · exact Or.inr hψ
        · simp)
    have hlast := isPK_snoc hE (PKStep.andI (l.map dual) [or l] (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
      have := hmE a ha; simpa using this)) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hdand
      · exact hd)
    have hfin := isPK_snoc hlast (PKStep.weak [and (l.map dual), or l] [or l, and (l.map dual)]
      (by simp) (by intro x hx; simp at hx ⊢; tauto)) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hd
      · exact hdand)
    refine ⟨Gl ++ E ++ [[and (l.map dual), or l]] ++ [[or l, and (l.map dual)]],
      by simpa [List.append_assoc] using hfin, by rw [dual_or]; simp, ?_⟩
    simp only [derivSize_append]
    have e1 : derivSize [[and (l.map dual), or l]] = 1 + (size (and (l.map dual)) + size (or l)) := by
      simp [derivSize]
    have e1' : derivSize [[or l, and (l.map dual)]] = 1 + (size (or l) + size (and (l.map dual))) := by
      simp [derivSize]
    have e2 : size (and (l.map dual)) = SS + 1 := by
      have := csize_dual_map l; unfold csize at this; rw [size_and, this]
    have hc := sum_cubes l
    have hlen := len_le_sum l
    try rw [← hSS] at hc
    try rw [← hSS] at hlen
    have h1 : (l.map fun ψ => 20 * size ψ ^ 3).sum = 20 * (l.map fun ψ => size ψ ^ 3).sum := by
      rw [List.sum_map_mul_left]
    have h2 : l.length * (3 * (2 + SS + SS)) ≤ SS * (3 * (2 + SS + SS)) :=
      Nat.mul_le_mul_right _ hlen
    rw [hSz]
    nlinarith [Nat.zero_le SS, Nat.zero_le (SS * SS), Nat.zero_le (SS * SS * SS)]

end RefWPHP.Dev.Gadget
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.E339
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget

variable {V V' : Type}

def img (σ : V → PKFormula V') (Γ : Cedent V) : Cedent V' := Γ.map (subst σ)

theorem csize_img (σ : V → PKFormula V') (S : ℕ) (hσ : ∀ x, size (σ x) ≤ S) (Γ : Cedent V) :
    csize (img σ Γ) ≤ (S + 1) * csize Γ := by
  unfold img csize
  rw [List.map_map]
  calc ((Γ.map ((size) ∘ subst σ))).sum ≤ (Γ.map fun x => (S + 1) * size x).sum :=
        List.sum_le_sum (fun x _ => size_subst σ S hσ x)
    _ = (S + 1) * (Γ.map size).sum := by rw [List.sum_map_mul_left]

theorem img_depth (σ : V → PKFormula V') (hσ : ∀ x, depth (σ x) ≤ 2) (d : ℕ) (Γ : Cedent V)
    (h : ∀ φ ∈ Γ, depth φ ≤ d) : ∀ φ ∈ img σ Γ, depth φ ≤ d + 2 := by
  intro φ hφ
  simp only [img, List.mem_map] at hφ
  obtain ⟨a, ha, rfl⟩ := hφ
  have := depth_subst σ hσ a; have := h a ha; omega

theorem translate (Φ : Set (Cedent V)) (Ψ : Set (Cedent V')) (σ : V → PKFormula V') (d S : ℕ)
    (hσd : ∀ x, depth (σ x) ≤ 2) (hσs : ∀ x, size (σ x) ≤ S)
    (R : List (Cedent V)) (hR : IsPKDerivation d Φ R)
    (ρ : List (Cedent V')) (hρ : IsPKDerivation (d + 2) Ψ ρ)
    (hΦρ : ∀ Γ ∈ Φ, img σ Γ ∈ ρ) :
    ∀ i, i ≤ R.length → ∃ E : List (Cedent V'), IsPKDerivation (d + 2) Ψ (ρ ++ E) ∧
      (∀ Γ ∈ R.take i, img σ Γ ∈ ρ ++ E) ∧
      derivSize E ≤ 20 * (S + 1) ^ 3 * derivSize (R.take i) ∧
      (0 < i → (ρ ++ E).getLast? = ((R.take i).getLast?).map (img σ)) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨[], by simpa using hρ, by simp, by simp [derivSize], by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨E, hE, hmem, hsz, _⟩ := ih (by omega)
    have hlt : i < R.length := by omega
    have hstep := hR i hlt
    have htk : R.take (i + 1) = R.take i ++ [R[i]] := List.take_succ_eq_append_getElem hlt
    generalize R[i] = Γ at hstep htk
    obtain ⟨hs, hdΓ0⟩ := hstep
    have hdΓ : ∀ φ ∈ img σ Γ, depth φ ≤ d + 2 := img_depth σ hσd d Γ hdΓ0
    have hcost : 1 + csize (img σ Γ) ≤ (S + 1) * (1 + csize Γ) := by
      have := csize_img σ S hσs Γ; nlinarith
    have hbig : (S + 1) * (1 + csize Γ) ≤ 20 * (S + 1) ^ 3 * (1 + csize Γ) := by
      have : S + 1 ≤ 20 * (S + 1) ^ 3 := by nlinarith [Nat.zero_le S, Nat.zero_le (S * S), Nat.zero_le (S*S*S)]
      nlinarith
    have adv : ∀ E1 : List (Cedent V'), IsPKDerivation (d + 2) Ψ (ρ ++ E1) →
        (∀ x ∈ ρ ++ E, x ∈ ρ ++ E1) → PKStep Ψ (ρ ++ E1) (img σ Γ) →
        derivSize E1 + (1 + csize (img σ Γ)) ≤ derivSize E + 20 * (S + 1) ^ 3 * (1 + csize Γ) →
        ∃ E' : List (Cedent V'), IsPKDerivation (d + 2) Ψ (ρ ++ E') ∧
          (∀ Γ' ∈ R.take (i + 1), img σ Γ' ∈ ρ ++ E') ∧
          derivSize E' ≤ 20 * (S + 1) ^ 3 * derivSize (R.take (i + 1)) ∧
          (0 < i + 1 → (ρ ++ E').getLast? = ((R.take (i + 1)).getLast?).map (img σ)) := by
      intro E1 hE1 hsub hst hs1
      refine ⟨E1 ++ [img σ Γ], by simpa [List.append_assoc] using isPK_snoc hE1 hst hdΓ, ?_, ?_, ?_⟩
      · intro Γ' hΓ'
        rw [htk] at hΓ'
        simp only [List.mem_append, List.mem_singleton] at hΓ'
        rcases hΓ' with h | rfl
        · rcases List.mem_append.1 (hsub _ (hmem Γ' h)) with h' | h'
          · exact List.mem_append_left _ h'
          · exact List.mem_append_right _ (List.mem_append_left _ h')
        · simp
      · rw [derivSize_append, htk, derivSize_append]
        have e : derivSize [img σ Γ] = 1 + csize (img σ Γ) := by simp [derivSize, csize]
        have e' : derivSize [Γ] = 1 + csize Γ := by simp [derivSize, csize]
        rw [e, e']
        nlinarith
      · intro _; rw [htk]; simp
    have mem_ρE : ∀ Γ' ∈ R.take i, img σ Γ' ∈ ρ ++ E := hmem
    have wk : ∀ (Δ : Cedent V'), Δ ∈ ρ ++ E → PKStep Ψ (ρ ++ E) Δ :=
      fun Δ h => PKStep.weak Δ Δ h (fun x hx => hx)
    cases hs with
    | hyp _ h =>
      exact adv E hE (fun x hx => hx) (wk _ (by simp [hΦρ _ h])) (by nlinarith)
    | lem v =>
      have himg : img σ [pos v, neg v] = [σ v, dual (σ v)] := by simp [img, subst_pos, subst_neg]
      obtain ⟨G, hG, hmG, hsG⟩ := lem_gadget (σ v) (d + 2) (by have := hσd v; omega)
      have hE1 : IsPKDerivation (d + 2) Ψ (ρ ++ (E ++ G)) := by
        simpa [List.append_assoc] using isPK_append hE hG (Set.empty_subset _)
      have hsv : size (σ v) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left (hσs v) 3
      have hcs : csize ([pos v, neg v] : Cedent V) = 2 := by simp [csize, size]
      refine adv (E ++ G) hE1 (fun x hx => by simp only [List.mem_append] at hx ⊢; tauto)
        (by rw [himg]; exact PKStep.weak _ _ (List.mem_append_right _ (List.mem_append_right _ hmG)) (fun x hx => hx)) ?_
      rw [derivSize_append]
      rw [hcs] at hcost ⊢
      nlinarith [Nat.zero_le S, Nat.zero_le (S * S), Nat.zero_le (S * S * S)]
    | andI φs Γ' h =>
      have himg : img σ (and φs :: Γ') = and (φs.map (subst σ)) :: img σ Γ' := by
        simp [img, subst_and]
      refine adv E hE (fun x hx => hx) ?_ (by nlinarith)
      rw [himg]
      refine PKStep.andI _ _ ?_
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact hmem (a :: Γ') (h a ha) |> fun t => by simpa [img] using t
    | orI φs Γ' h =>
      have himg : img σ (or φs :: Γ') = or (φs.map (subst σ)) :: img σ Γ' := by
        simp [img, subst_or]
      refine adv E hE (fun x hx => hx) ?_ (by nlinarith)
      rw [himg]
      refine PKStep.orI _ _ ?_
      have := hmem _ h
      simpa [img] using this
    | weak Γ' _ h hs' =>
      refine adv E hE (fun x hx => hx) ?_ (by nlinarith)
      exact PKStep.weak (img σ Γ') _ (hmem _ h) (List.map_subset _ hs')
    | cut1 φ _ h1 h2 =>
      refine adv E hE (fun x hx => hx) ?_ (by nlinarith)
      refine PKStep.cut1 (subst σ φ) (img σ Γ) ?_ ?_
      · simpa [img] using hmem _ h1
      · simpa [img, subst_dual] using hmem _ h2
    | cutAnd φs _ h1 h2 =>
      refine adv E hE (fun x hx => hx) ?_ (by nlinarith)
      refine PKStep.cutAnd (φs.map (subst σ)) (img σ Γ) ?_ ?_
      · simpa [img, subst_and] using hmem _ h1
      · have := hmem _ h2
        simp only [img, List.map_append, List.map_map] at this ⊢
        have e : (subst σ ∘ dual) = (dual ∘ subst σ) := by
          funext x; simp [subst_dual]
        simpa [Function.comp_def, subst_dual] using this

theorem eq_3_39 : ∃ c₀ : ℕ, ∀ {V V' : Type} (Φ : Set (Cedent V)) (Ψ : Set (Cedent V'))
    (σ : V → PKFormula V') (d S T P : ℕ),
    (∀ x, depth (σ x) ≤ 2) → (∀ x, size (σ x) ≤ S) →
    (∃ ρ : List (Cedent V), IsPKRefutation d Φ ρ ∧ derivSize ρ ≤ T) →
    (∃ ρ : List (Cedent V'), IsPKDerivation (d + 2) Ψ ρ ∧
      (∀ Γ ∈ Φ, Γ.map (subst σ) ∈ ρ) ∧ derivSize ρ ≤ P) →
    ∃ ρ' : List (Cedent V'), IsPKRefutation (d + 2) Ψ ρ' ∧
      derivSize ρ' ≤ P + T * (S + 2) ^ c₀ := by
  refine ⟨8, ?_⟩
  intro V V' Φ Ψ σ d S T P hσd hσs ⟨R, ⟨hR, hlast⟩, hT⟩ ⟨ρ, hρ, hΦρ, hP⟩
  have hne : 0 < R.length := by
    rcases Nat.eq_zero_or_pos R.length with h | h
    · rw [List.length_eq_zero_iff] at h; subst h; simp at hlast
    · exact h
  obtain ⟨E, hE, _, hsz, hl⟩ := translate Φ Ψ σ d S hσd hσs R hR ρ hρ hΦρ R.length le_rfl
  rw [List.take_length] at hsz hl
  refine ⟨ρ ++ E, ⟨hE, ?_⟩, ?_⟩
  · rw [hl hne, hlast]; simp [img]
  · rw [derivSize_append]
    have h1 : 20 * (S + 1) ^ 3 * derivSize R ≤ 20 * (S + 1) ^ 3 * T := Nat.mul_le_mul_left _ hT
    have h2 : 20 * (S + 1) ^ 3 ≤ (S + 2) ^ 8 := by
      have a : 20 ≤ (S + 2) ^ 5 :=
        calc 20 ≤ 2 ^ 5 := by norm_num
          _ ≤ (S + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have b : (S + 1) ^ 3 ≤ (S + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 20 * (S + 1) ^ 3 ≤ (S + 2) ^ 5 * (S + 2) ^ 3 := Nat.mul_le_mul a b
        _ = (S + 2) ^ 8 := by ring
    have h3 : 20 * (S + 1) ^ 3 * T ≤ T * (S + 2) ^ 8 := by
      rw [mul_comm T]; exact Nat.mul_le_mul_right _ h2
    omega

end RefWPHP.Dev.E339
end

section
namespace RefWPHP

open PKFormula

theorem chk_eq_3_39 : ∃ c₀ : ℕ, ∀ {V V' : Type} (Φ : Set (Cedent V)) (Ψ : Set (Cedent V'))
    (σ : V → PKFormula V') (d S T P : ℕ),
    (∀ x, depth (σ x) ≤ 2) → (∀ x, size (σ x) ≤ S) →
    (∃ ρ : List (Cedent V), IsPKRefutation d Φ ρ ∧ derivSize ρ ≤ T) →
    (∃ ρ : List (Cedent V'), IsPKDerivation (d + 2) Ψ ρ ∧
      (∀ Γ ∈ Φ, Γ.map (subst σ) ∈ ρ) ∧ derivSize ρ ≤ P) →
    ∃ ρ' : List (Cedent V'), IsPKRefutation (d + 2) Ψ ρ' ∧
      derivSize ρ' ≤ P + T * (S + 2) ^ c₀ := RefWPHP.Dev.E339.eq_3_39

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_eq_3_39 := @RefWPHP.chk_eq_3_39
