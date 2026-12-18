-- Prove2me | solution 1 for IntersubjGPT.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:51:14.597127+00:00
-- url     : https://prove2.me/submissions/2f7dbb05-20f9-4a86-a0f1-3cc49053d8e0

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_97.hex_ca.Thm_IntersubjGPT_proposition_1

open IntersubjGPT

namespace L6

section Part1

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
/-- Extension by zero of a function on `S`. -/
noncomputable def extz (S : Set E) (f : S → ℝ) : E → ℝ :=
  fun x => if h : x ∈ S then f ⟨x, h⟩ else 0

lemma extz_apply (S : Set E) (f : S → ℝ) (s : S) : extz S f s = f s := by
  simp [extz, s.2]

lemma isAffineOn_comb {S : Set E} {f : S → ℝ} (hf : IsAffineOn S f) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hxy : a • x + b • y ∈ S) :
    f ⟨a • x + b • y, hxy⟩ = a * f ⟨x, hx⟩ + b * f ⟨y, hy⟩ := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact hf ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hxy⟩ a ha (by linarith) rfl

lemma extz_comb {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    extz S f (a • x + b • y) = a • extz S f x + b • extz S f y := by
  have hxy := hS hx hy ha hb hab
  simp only [extz, dif_pos hxy, dif_pos hx, dif_pos hy, smul_eq_mul]
  exact isAffineOn_comb hf hx hy ha hb hab hxy

lemma convexOn_extz {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) :
    ConvexOn ℝ S (extz S f) :=
  ⟨hS, fun _ hx _ hy _ _ ha hb hab => (extz_comb hS hf hx hy ha hb hab).le⟩

lemma concaveOn_extz {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f) :
    ConcaveOn ℝ S (extz S f) :=
  ⟨hS, fun _ hx _ hy _ _ ha hb hab => (extz_comb hS hf hx hy ha hb hab).ge⟩

/-- Jensen's equality for an affine function on a convex set. -/
lemma affine_sum {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f)
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (p : ι → S) (hw0 : ∀ i ∈ t, 0 ≤ w i)
    (hw1 : ∑ i ∈ t, w i = 1) (r : S) (hr : (r : E) = ∑ i ∈ t, w i • (p i : E)) :
    f r = ∑ i ∈ t, w i * f (p i) := by
  have h1 := (convexOn_extz hS hf).map_sum_le hw0 hw1 (p := fun i => (p i : E))
    (fun i _ => (p i).2)
  have h2 := (concaveOn_extz hS hf).le_map_sum hw0 hw1 (p := fun i => (p i : E))
    (fun i _ => (p i).2)
  rw [← hr, extz_apply] at h1 h2
  simp only [extz_apply, smul_eq_mul] at h1 h2
  linarith

/-- An affine function on a convex set respects every affine combination of points of the set
whose value lies in the set. -/
lemma affine_rep {S : Set E} (hS : Convex ℝ S) {f : S → ℝ} (hf : IsAffineOn S f)
    {ι : Type*} [Fintype ι] (p : ι → S) (w : ι → ℝ) (hw1 : ∑ i, w i = 1) (r : S)
    (hr : (r : E) = ∑ i, w i • (p i : E)) : f r = ∑ i, w i * f (p i) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hmpos : 0 < m := by
    rw [hm]; exact_mod_cast Fintype.card_pos
  set W : ℝ := ∑ i, |w i| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hden : 0 < 1 + m * W := by positivity
  set ε : ℝ := 1 / (1 + m * W) with hε
  have hεpos : 0 < ε := by positivity
  have hkey : ε * (1 + m * W) = 1 := by rw [hε]; field_simp
  have hεle : ε ≤ 1 := by nlinarith [mul_nonneg hmpos.le hW0]
  set c : ι → ℝ := fun i => (1 - ε) / m + ε * w i with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    have h1 : -W ≤ w i := by
      have h2 := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg (w i))
        (Finset.mem_univ i)
      have h3 := neg_abs_le (w i)
      linarith
    have h4 : (1 - ε) / m = ε * W := by
      field_simp
      linarith
    show 0 ≤ (1 - ε) / m + ε * w i
    rw [h4]
    nlinarith
  have hc1 : ∑ i, c i = 1 := by
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hw1]
    rw [← hm]
    field_simp
    ring
  set b : E := ∑ i, (1 / m) • (p i : E) with hbdef
  have hsum1 : ∑ _i : ι, (1 / m) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hm]; field_simp
  have hb : b ∈ S := hS.sum_mem (fun i _ => by positivity) hsum1 (fun i _ => (p i).2)
  set q : E := ∑ i, c i • (p i : E) with hqdef
  have hq : q ∈ S := hS.sum_mem (fun i _ => hc0 i) hc1 (fun i _ => (p i).2)
  have hqeq : q = ε • (r : E) + (1 - ε) • b := by
    rw [hqdef, hbdef, hr, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [hc]
    ring
  have e1 : f ⟨q, hq⟩ = ∑ i, c i * f (p i) :=
    affine_sum hS hf _ c p (fun i _ => hc0 i) hc1 _ rfl
  have e2 : f ⟨b, hb⟩ = ∑ i, (1 / m) * f (p i) :=
    affine_sum hS hf _ _ p (fun i _ => by positivity) hsum1 _ rfl
  have e3 : f ⟨q, hq⟩ = ε * f r + (1 - ε) * f ⟨b, hb⟩ :=
    hf r ⟨b, hb⟩ ⟨q, hq⟩ ε hεpos.le hεle hqeq
  have e4 : ∑ i, c i * f (p i) = (1 - ε) / m * ∑ i, f (p i) + ε * ∑ i, w i * f (p i) := by
    simp only [hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have e5 : ∑ i, (1 / m) * f (p i) = (1 / m) * ∑ i, f (p i) := by
    rw [Finset.mul_sum]
  rw [e1, e4, e2, e5] at e3
  have : ε * f r = ε * ∑ i, w i * f (p i) := by
    have h6 : (1 - ε) / m * ∑ i, f (p i) = (1 - ε) * (1 / m * ∑ i, f (p i)) := by ring
    linarith
  exact mul_left_cancel₀ hεpos.ne' this

end Part1

section Coord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Barycentric coordinates on the affine span of `S`, given by finitely many points of `S`. -/
lemma exists_coords (S : Set E) :
    ∃ (n : ℕ) (p : Fin n → S) (L : Fin n → E →ᵃ[ℝ] ℝ),
      ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E) := by
  classical
  obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℝ E S
  obtain ⟨t', htt', hind', hspan'⟩ := exists_subset_affineIndependent_affineSpan_eq_top hind
  let b : AffineBasis t' ℝ E := ⟨fun x => (x : E), hind', by simpa using hspan'⟩
  have htfin : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ hind
  haveI : Fintype t := htfin.fintype
  let eqv := Fintype.equivFin t
  let n := Fintype.card t
  let p : Fin n → S := fun j => ⟨((eqv.symm j : t) : E), hts (eqv.symm j).2⟩
  let L : Fin n → E →ᵃ[ℝ] ℝ := fun i => b.coord ⟨eqv.symm i, htt' (eqv.symm i).2⟩
  have hLp : ∀ i j, L i (p j) = if i = j then 1 else 0 := by
    intro i j
    have e : L i (p j) = b.coord ⟨eqv.symm i, htt' (eqv.symm i).2⟩
        (b ⟨eqv.symm j, htt' (eqv.symm j).2⟩) := rfl
    rw [e]
    split_ifs with h
    · subst h
      exact b.coord_apply_eq _
    · refine b.coord_apply_ne ?_
      intro h'
      apply h
      have h'' : ((eqv.symm i : t) : E) = ((eqv.symm j : t) : E) := congrArg (fun z : t' => (z : E)) h'
      exact eqv.symm.injective (Subtype.ext h'')
  refine ⟨n, p, L, ?_⟩
  intro s hs
  have hrange : Set.range (fun j => (p j : E)) = t := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (eqv.symm j).2
    · intro hx
      exact ⟨eqv ⟨x, hx⟩, by simp [p]⟩
  have hs' : s ∈ affineSpan ℝ (Set.range (fun j => (p j : E))) := by
    rw [hrange, hspan]
    exact subset_affineSpan ℝ S hs
  obtain ⟨w, hw1, hw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hs'
  have hLs : ∀ i, L i s = w i := by
    intro i
    have h1 := Finset.map_affineCombination Finset.univ (fun j => (p j : E)) w hw1 (L i)
    rw [← hw] at h1
    rw [h1, Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]
    simp [hLp]
  have hLs' : (fun i => L i s) = w := funext hLs
  refine ⟨by rw [hLs', hw1], ?_⟩
  simp only [hLs]
  conv_lhs => rw [hw]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]

end Coord


section Affine

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma isAffineOn_const' (S : Set E) (c : ℝ) : IsAffineOn S (fun _ => c) := by
  intro s t r θ _ _ _; ring

lemma isAffineOn_one (S : Set E) : IsAffineOn S (1 : S → ℝ) := by
  intro s t r θ _ _ _; simp

lemma aff_add {S : Set E} {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f + g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.add_apply, hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_smul {S : Set E} {f : S → ℝ} (hf : IsAffineOn S f) (k : ℝ) :
    IsAffineOn S (k • f) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.smul_apply, smul_eq_mul, hf s t r θ h0 h1 hr]; ring

lemma aff_sub {S : Set E} {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f - g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.sub_apply, hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

/-- Indecomposability (up to scaling): every nonnegative affine function below a multiple
of `f` is a multiple of `f`. -/
def Indec (S : Set E) (f : S → ℝ) : Prop :=
  ∀ c : S → ℝ, IsAffineOn S c → 0 ≤ c → ∀ k : ℝ, c ≤ k • f → ∃ t : ℝ, c = t • f

lemma Indec.smul {S : Set E} {f : S → ℝ} (hf : Indec S f) {m : ℝ} (hm : 0 < m) :
    Indec S (m • f) := by
  intro c hc hc0 k hck
  obtain ⟨t, ht⟩ := hf c hc hc0 (k * m) (by rw [mul_smul]; exact hck)
  refine ⟨t / m, ?_⟩
  rw [ht, smul_smul, div_mul_cancel₀ t hm.ne']

end Affine

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma rep {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S} {L : Fin n → E →ᵃ[ℝ] ℝ}
    (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {f : S → ℝ} (hf : IsAffineOn S f) (s : S) : f s = ∑ i, L i s * f (p i) :=
  affine_rep hS hf p (fun i => L i s) (hL s s.2).1 s (hL s s.2).2

lemma eq_zero_of_sig {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {f : S → ℝ} (hf : IsAffineOn S f) (hf0 : 0 ≤ f) (hsig : ∑ i, f (p i) = 0) : f = 0 := by
  have h : ∀ i, f (p i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf0 (p j))).1 hsig i (Finset.mem_univ i)
  funext s
  rw [rep hS hL hf s]
  simp [h]

/-- The base of the cone of nonnegative affine functions. -/
def Bset (S : Set E) {n : ℕ} (p : Fin n → S) : Set (S → ℝ) :=
  {f | IsAffineOn S f ∧ 0 ≤ f ∧ ∑ i, f (p i) = 1}

lemma Bset_convex (S : Set E) {n : ℕ} (p : Fin n → S) : Convex ℝ (Bset S p) := by
  intro f hf g hg a b ha hb hab
  refine ⟨aff_add (aff_smul hf.1 a) (aff_smul hg.1 b), ?_, ?_⟩
  · intro s
    have h1 := hf.2.1 s
    have h2 := hg.2.1 s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.2.2, hg.2.2]
    linarith

lemma isClosed_isAffineOn (S : Set E) : IsClosed {f : S → ℝ | IsAffineOn S f} := by
  simp only [IsAffineOn, Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun r =>
    isClosed_iInter fun θ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply r)
    ((continuous_const.mul (continuous_apply s)).add (continuous_const.mul (continuous_apply t)))

lemma Bset_compact {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E)) :
    IsCompact (Bset S p) := by
  have hsub : Bset S p ⊆
      Set.pi Set.univ (fun s : S => Set.Icc (-(∑ i, |L i s|)) (∑ i, |L i s|)) := by
    intro f hf s _
    have hrep := rep hS hL hf.1 s
    have hb : ∀ i, 0 ≤ f (p i) ∧ f (p i) ≤ 1 := by
      intro i
      refine ⟨hf.2.1 (p i), ?_⟩
      have := Finset.single_le_sum (f := fun j => f (p j)) (fun j _ => hf.2.1 (p j))
        (Finset.mem_univ i)
      rw [hf.2.2] at this
      exact this
    have habs : |f s| ≤ ∑ i, |L i s| := by
      rw [hrep]
      calc |∑ i, L i s * f (p i)| ≤ ∑ i, |L i s * f (p i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |L i s| := Finset.sum_le_sum (fun i _ => by
            rw [abs_mul]
            have h := hb i
            calc |L i s| * |f (p i)| ≤ |L i s| * 1 := by
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  rw [abs_of_nonneg h.1]; exact h.2
              _ = |L i s| := mul_one _)
    exact abs_le.1 habs
  have h2 : IsClosed {f : S → ℝ | 0 ≤ f} := by
    have : {f : S → ℝ | 0 ≤ f} = ⋂ s, {f | 0 ≤ f s} := by
      ext f; simp [Pi.le_def]
    rw [this]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have h3 : IsClosed {f : S → ℝ | ∑ i, f (p i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const
  have hclosed : IsClosed (Bset S p) := by
    have : Bset S p = {f | IsAffineOn S f} ∩ {f | 0 ≤ f} ∩ {f | ∑ i, f (p i) = 1} := by
      ext f; simp [Bset, and_assoc]
    rw [this]
    exact ((isClosed_isAffineOn S).inter h2).inter h3
  exact (isCompact_univ_pi (fun s => isCompact_Icc)).of_isClosed_subset hclosed hsub

lemma indec_of_extreme {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {e : S → ℝ} (he : e ∈ (Bset S p).extremePoints ℝ)
    {c : S → ℝ} (hc : IsAffineOn S c) (hc0 : 0 ≤ c) (hce : c ≤ e) : ∃ t : ℝ, c = t • e := by
  obtain ⟨heB, hext⟩ := mem_extremePoints.1 he
  set α := ∑ i, c (p i) with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg (fun i _ => hc0 (p i))
  have hα1 : α ≤ 1 := by rw [← heB.2.2]; exact Finset.sum_le_sum (fun i _ => hce (p i))
  have hd : IsAffineOn S (e - c) := aff_sub heB.1 hc
  have hd0 : 0 ≤ e - c := sub_nonneg.2 hce
  have hdsig : ∑ i, (e - c) (p i) = 1 - α := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, heB.2.2, hα]
  rcases eq_or_lt_of_le hα0 with h0 | h0
  · refine ⟨0, ?_⟩
    rw [eq_zero_of_sig hS hL hc hc0 h0.symm, zero_smul]
  rcases eq_or_lt_of_le hα1 with h1 | h1
  · refine ⟨1, ?_⟩
    have := eq_zero_of_sig hS hL hd hd0 (by rw [hdsig, h1]; ring)
    rw [one_smul]
    exact (sub_eq_zero.1 this).symm
  · have hx1 : α⁻¹ • c ∈ Bset S p := by
      refine ⟨aff_smul hc _, ?_, ?_⟩
      · intro s
        have := hc0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hα]
        field_simp
    have hx2 : (1 - α)⁻¹ • (e - c) ∈ Bset S p := by
      have h1' : 0 < 1 - α := by linarith
      refine ⟨aff_smul hd _, ?_, ?_⟩
      · intro s
        have := hd0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [hdsig]
        field_simp
    have hseg : e ∈ openSegment ℝ (α⁻¹ • c) ((1 - α)⁻¹ • (e - c)) := by
      refine ⟨α, 1 - α, h0, by linarith, by ring, ?_⟩
      have h1' : (1 - α) ≠ 0 := by linarith
      rw [smul_smul, smul_smul, mul_inv_cancel₀ h0.ne', mul_inv_cancel₀ h1', one_smul, one_smul]
      abel
    have := (hext _ hx1 _ hx2 hseg).1
    refine ⟨α, ?_⟩
    rw [← this, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

lemma indec_ext {S : Set E} (hS : Convex ℝ S) {n : ℕ} {p : Fin n → S}
    {L : Fin n → E →ᵃ[ℝ] ℝ} (hL : ∀ s ∈ S, ∑ i, L i s = 1 ∧ s = ∑ i, L i s • (p i : E))
    {e : S → ℝ} (he : e ∈ (Bset S p).extremePoints ℝ) : Indec S e := by
  intro c hc hc0 k hck
  have he0 : 0 ≤ e := (mem_extremePoints.1 he).1.2.1
  by_cases hk : k ≤ 0
  · refine ⟨0, ?_⟩
    funext s
    have h1 := hck s
    have h2 := hc0 s
    have h3 := he0 s
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_smul] at h1 h2 h3 ⊢
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hk h3]
  · push_neg at hk
    obtain ⟨t, ht⟩ := indec_of_extreme hS hL he (aff_smul hc k⁻¹)
      (by
        intro s
        have := hc0 s
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        positivity)
      (by
        intro s
        have := hck s
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [inv_mul_le_iff₀ hk]
        exact this)
    refine ⟨k * t, ?_⟩
    have : c = k • (k⁻¹ • c) := by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
    rw [this, ht, smul_smul]

end Base

section Meas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma not_sharp_two {S : Set E} {a : S → ℝ} (ha : a ∈ effects S) (s0 : S) (has : a s0 = 1)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ IsSharp (effects S) 1 ![k • a, 1 - k • a] := by
  intro h
  have hm0 : 0 < min k (1 - k) := lt_min hk0 (by linarith)
  have hmk : min k (1 - k) ≤ k := min_le_left _ _
  have hm1 : min k (1 - k) ≤ 1 - k := min_le_right _ _
  have hc : min k (1 - k) • a ∈ effects S := by
    refine ⟨aff_smul ha.1 _, ?_, ?_⟩
    · intro s
      have := ha.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have h1 := ha.2.1 s
      have h2 := ha.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
      nlinarith
  have hle1 : min k (1 - k) • a ≤ ![k • a, 1 - k • a] 0 := by
    intro s
    have h1 := ha.2.1 s
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    nlinarith
  have hle2 : min k (1 - k) • a ≤ ![k • a, 1 - k • a] 1 := by
    intro s
    have h1 := ha.2.1 s
    have h2 := ha.2.2 s
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
    nlinarith
  have := h 0 1 (by decide) _ hc hle1 hle2 s0
  simp only [Pi.smul_apply, smul_eq_mul, has, mul_one, sub_self, Pi.one_apply, zero_mul] at this
  linarith

/-- The core step of Lemma 6: if every intersubjective three-outcome measurement is completely
intersubjective, two non-proportional indecomposable effects of unit norm sum to at most `1`. -/
lemma pair_le_one (Sys : GPTSystem E)
    (H : ∀ A : Fin 3 → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin 3) →
      IsIntersubjective (effects Sys.S) 1 A → IsCompletelyIntersubjective (effects Sys.S) 1 A)
    {a b : Sys.S → ℝ} (ha : a ∈ effects Sys.S) (hb : b ∈ effects Sys.S) (sa sb : Sys.S)
    (has : a sa = 1) (hbs : b sb = 1) (hia : Indec Sys.S a) (hib : Indec Sys.S b)
    (hab : ∀ t : ℝ, a ≠ t • b) : ∀ s, a s + b s ≤ 1 := by
  -- first maximisation
  set L1 : Set ℝ := {l | 0 ≤ l ∧ ∀ s, l * a s + (1 / 2) * b s ≤ 1} with hL1
  have hL1ne : (1 / 2 : ℝ) ∈ L1 := ⟨by norm_num, fun s => by
    have := ha.2.2 s; have := hb.2.2 s
    simp only [Pi.one_apply] at *
    linarith⟩
  have hL1bdd : ∀ l ∈ L1, l ≤ 1 := fun l hl => by
    have h1 := hl.2 sa
    have h2 := hb.2.1 sa
    rw [has] at h1
    simp only [Pi.zero_apply] at h2
    linarith
  have hL1closed : IsClosed L1 := by
    have : L1 = Set.Ici 0 ∩ ⋂ s, {l : ℝ | l * a s + (1 / 2) * b s ≤ 1} := by
      ext l; simp [hL1]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun s =>
      isClosed_le ((continuous_id.mul continuous_const).add continuous_const) continuous_const)
  set l1 := sSup L1 with hl1def
  have hbdd1 : BddAbove L1 := ⟨1, hL1bdd⟩
  have hl1mem : l1 ∈ L1 := hL1closed.csSup_mem ⟨_, hL1ne⟩ hbdd1
  have hl1ge : 1 / 2 ≤ l1 := le_csSup hbdd1 hL1ne
  have hl1le : l1 ≤ 1 := hL1bdd _ hl1mem
  have hl1max : ∀ l ∈ L1, l ≤ l1 := fun l hl => le_csSup hbdd1 hl
  -- second maximisation
  set L2 : Set ℝ := {m | 0 ≤ m ∧ ∀ s, l1 * a s + m * b s ≤ 1} with hL2
  have hL2ne : (1 / 2 : ℝ) ∈ L2 := ⟨by norm_num, fun s => hl1mem.2 s⟩
  have hL2bdd : ∀ m ∈ L2, m ≤ 1 := fun m hm => by
    have h1 := hm.2 sb
    have h2 := ha.2.1 sb
    rw [hbs] at h1
    simp only [Pi.zero_apply] at h2
    nlinarith [hl1mem.1]
  have hL2closed : IsClosed L2 := by
    have : L2 = Set.Ici 0 ∩ ⋂ s, {m : ℝ | l1 * a s + m * b s ≤ 1} := by
      ext m; simp [hL2]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun s =>
      isClosed_le (continuous_const.add (continuous_id.mul continuous_const)) continuous_const)
  set m1 := sSup L2 with hm1def
  have hbdd2 : BddAbove L2 := ⟨1, hL2bdd⟩
  have hm1mem : m1 ∈ L2 := hL2closed.csSup_mem ⟨_, hL2ne⟩ hbdd2
  have hm1ge : 1 / 2 ≤ m1 := le_csSup hbdd2 hL2ne
  have hm1le : m1 ≤ 1 := hL2bdd _ hm1mem
  have hm1max : ∀ m ∈ L2, m ≤ m1 := fun m hm => le_csSup hbdd2 hm
  have hl10 : 0 ≤ l1 := by linarith
  have hm10 : 0 ≤ m1 := by linarith
  -- the three effects
  have hA0 : l1 • a ∈ effects Sys.S := by
    refine ⟨aff_smul ha.1 _, ?_, ?_⟩
    · intro s
      have := ha.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have h1 := ha.2.1 s
      have h2 := ha.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
      nlinarith
  have hA1 : m1 • b ∈ effects Sys.S := by
    refine ⟨aff_smul hb.1 _, ?_, ?_⟩
    · intro s
      have := hb.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have h1 := hb.2.1 s
      have h2 := hb.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at h1 h2 ⊢
      nlinarith
  have hA2 : 1 - l1 • a - m1 • b ∈ effects Sys.S := by
    refine ⟨aff_sub (aff_sub (isAffineOn_one _) (aff_smul ha.1 _)) (aff_smul hb.1 _), ?_, ?_⟩
    · intro s
      have := hm1mem.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Pi.one_apply] at this ⊢
      linarith
    · intro s
      have h1 := ha.2.1 s
      have h2 := hb.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢
      nlinarith
  set A : Fin 3 → Sys.S → ℝ := ![l1 • a, m1 • b, 1 - l1 • a - m1 • b] with hAdef
  have hAmeas : A ∈ Meas (effects Sys.S) 1 (Fin 3) := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact hA0
      · exact hA1
      · exact hA2
    · rw [Fin.sum_univ_three]
      simp only [hAdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      abel
  -- sharpness of A
  have S01 : ∀ c ∈ effects Sys.S, c ≤ l1 • a → c ≤ m1 • b → c ≤ 0 := by
    intro c hc h1 h2
    obtain ⟨t, ht⟩ := hia c hc.1 hc.2.1 l1 h1
    obtain ⟨t', ht'⟩ := hib c hc.1 hc.2.1 m1 h2
    by_cases htz : t = 0
    · rw [ht, htz, zero_smul]
    · exfalso
      apply hab (t' / t)
      have h3 : t • a = t' • b := ht.symm.trans ht'
      funext s
      have h4 := congrFun h3 s
      simp only [Pi.smul_apply, smul_eq_mul] at h4 ⊢
      field_simp
      linarith
  have S02 : ∀ c ∈ effects Sys.S, c ≤ l1 • a → c ≤ 1 - l1 • a - m1 • b → c ≤ 0 := by
    intro c hc h1 h2
    obtain ⟨t, ht⟩ := hia c hc.1 hc.2.1 l1 h1
    have ht0 : 0 ≤ t := by
      have := hc.2.1 sa
      rw [ht] at this
      simpa [has] using this
    have hmem : l1 + t ∈ L1 := by
      refine ⟨by linarith, fun s => ?_⟩
      have h2s := h2 s
      rw [ht] at h2s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] at h2s
      have := hb.2.1 s
      simp only [Pi.zero_apply] at this
      nlinarith [mul_nonneg (sub_nonneg.2 hm1ge) this]
    have h5 := hl1max _ hmem
    have ht00 : t = 0 := by linarith
    rw [ht, ht00, zero_smul]
  have S12 : ∀ c ∈ effects Sys.S, c ≤ m1 • b → c ≤ 1 - l1 • a - m1 • b → c ≤ 0 := by
    intro c hc h1 h2
    obtain ⟨t, ht⟩ := hib c hc.1 hc.2.1 m1 h1
    have ht0 : 0 ≤ t := by
      have := hc.2.1 sb
      rw [ht] at this
      simpa [hbs] using this
    have hmem : m1 + t ∈ L2 := by
      refine ⟨by linarith, fun s => ?_⟩
      have h2s := h2 s
      rw [ht] at h2s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] at h2s
      nlinarith
    have h5 := hm1max _ hmem
    have ht00 : t = 0 := by linarith
    rw [ht, ht00, zero_smul]
  have hAsharp : IsSharp (effects Sys.S) 1 A := by
    intro x x' hxx' c hc h1 h2
    have hz : (1 - 1 : ℝ) • (1 : Sys.S → ℝ) = 0 := by simp
    rw [hz]
    fin_cases x <;> fin_cases x'
    · exact absurd rfl hxx'
    · exact S01 c hc h1 h2
    · exact S02 c hc h1 h2
    · exact S01 c hc h2 h1
    · exact absurd rfl hxx'
    · exact S12 c hc h1 h2
    · exact S02 c hc h2 h1
    · exact S12 c hc h2 h1
    · exact absurd rfl hxx'
  have hAis : IsIntersubjective (effects Sys.S) 1 A := (proposition_1 Sys A hAmeas).2 hAsharp
  have hAcis := H A hAmeas hAis
  -- first coarse-graining
  have hB1eff1 : 1 - l1 • a ∈ effects Sys.S := by
    refine ⟨aff_sub (isAffineOn_one _) (aff_smul ha.1 _), ?_, ?_⟩
    · intro s
      have h1 := ha.2.1 s
      have h2 := ha.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Pi.one_apply] at h1 h2 ⊢
      nlinarith
    · intro s
      have h1 := ha.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, Pi.sub_apply] at h1 ⊢
      nlinarith
  have hB1meas : ![l1 • a, 1 - l1 • a] ∈ Meas (effects Sys.S) 1 (Fin 2) := by
    refine ⟨fun y => ?_, ?_⟩
    · fin_cases y
      · exact hA0
      · exact hB1eff1
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      abel
  have hcg1 : IsCoarseGraining A ![l1 • a, 1 - l1 • a] := by
    refine ⟨![0, 1, 1], fun y => ?_⟩
    fin_cases y
    · simp [Finset.sum_filter, Fin.sum_univ_three, hAdef]
    · simp [Finset.sum_filter, Fin.sum_univ_three, hAdef] <;> abel
  have hB1 : IsIntersubjective (effects Sys.S) 1 ![l1 • a, 1 - l1 • a] :=
    hAcis (Fin 2) _ hB1meas hcg1
  have hB1sharp := (proposition_1 Sys _ hB1meas).1 hB1
  have hl1eq : l1 = 1 := by
    by_contra hne
    exact not_sharp_two ha sa has (by linarith) (lt_of_le_of_ne hl1le hne) hB1sharp
  -- second coarse-graining
  have hB2eff1 : 1 - m1 • b ∈ effects Sys.S := by
    refine ⟨aff_sub (isAffineOn_one _) (aff_smul hb.1 _), ?_, ?_⟩
    · intro s
      have h1 := hb.2.1 s
      have h2 := hb.2.2 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Pi.one_apply] at h1 h2 ⊢
      nlinarith
    · intro s
      have h1 := hb.2.1 s
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, Pi.sub_apply] at h1 ⊢
      nlinarith
  have hB2meas : ![m1 • b, 1 - m1 • b] ∈ Meas (effects Sys.S) 1 (Fin 2) := by
    refine ⟨fun y => ?_, ?_⟩
    · fin_cases y
      · exact hA1
      · exact hB2eff1
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      abel
  have hcg2 : IsCoarseGraining A ![m1 • b, 1 - m1 • b] := by
    refine ⟨![1, 0, 1], fun y => ?_⟩
    fin_cases y
    · simp [Finset.sum_filter, Fin.sum_univ_three, hAdef]
    · simp [Finset.sum_filter, Fin.sum_univ_three, hAdef] <;> abel
  have hB2 : IsIntersubjective (effects Sys.S) 1 ![m1 • b, 1 - m1 • b] :=
    hAcis (Fin 2) _ hB2meas hcg2
  have hB2sharp := (proposition_1 Sys _ hB2meas).1 hB2
  have hm1eq : m1 = 1 := by
    by_contra hne
    exact not_sharp_two hb sb hbs (by linarith) (lt_of_le_of_ne hm1le hne) hB2sharp
  intro s
  have := hm1mem.2 s
  rw [hl1eq, hm1eq] at this
  linarith

end Meas

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem classical_of_H (Sys : GPTSystem E)
    (H : ∀ A : Fin 3 → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin 3) →
      IsIntersubjective (effects Sys.S) 1 A → IsCompletelyIntersubjective (effects Sys.S) 1 A)
    (hne : (Sys.S).Nonempty) : IsClassical Sys.S := by
  classical
  obtain ⟨n, p, L, hL⟩ := exists_coords Sys.S
  have hS := Sys.convex
  set B := Bset Sys.S p with hBdef
  set T := B.extremePoints ℝ with hTdef
  have hBc : IsCompact B := Bset_compact hS hL
  have hBcv : Convex ℝ B := Bset_convex Sys.S p
  have hKM : closure (convexHull ℝ T) = B := closure_convexHull_extremePoints hBc hBcv
  -- maximisers of affine functions
  have hmax : ∀ f : Sys.S → ℝ, ∃ x : Sys.S, IsAffineOn Sys.S f → ∀ y, f y ≤ f x := by
    intro f
    by_cases hf : IsAffineOn Sys.S f
    · have hcont : ContinuousOn (fun z => ∑ i, L i z * f (p i)) Sys.S :=
        (continuous_finsetSum _ (fun i _ =>
          (AffineMap.continuous_of_finiteDimensional (L i)).mul continuous_const)).continuousOn
      obtain ⟨x, hxS, hx⟩ := Sys.isCompact.exists_isMaxOn hne hcont
      refine ⟨⟨x, hxS⟩, fun _ y => ?_⟩
      rw [rep hS hL hf y, rep hS hL hf ⟨x, hxS⟩]
      exact isMaxOn_iff.1 hx y y.2
    · exact ⟨⟨hne.some, hne.some_mem⟩, fun h => absurd h hf⟩
  choose sOf hsOf using hmax
  set M : (Sys.S → ℝ) → ℝ := fun f => f (sOf f) with hMdef
  set a : (Sys.S → ℝ) → (Sys.S → ℝ) := fun f => (M f)⁻¹ • f with hadef
  have hMpos : ∀ e ∈ B, 0 < M e := by
    intro e he
    obtain ⟨i, hi⟩ : ∃ i, 0 < e (p i) := by
      by_contra h
      push_neg at h
      have : ∑ i, e (p i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith [he.2.2]
    exact lt_of_lt_of_le hi (hsOf e he.1 (p i))
  have ha_eff : ∀ e ∈ B, a e ∈ effects Sys.S := by
    intro e he
    have hM := hMpos e he
    refine ⟨aff_smul he.1 _, ?_, ?_⟩
    · intro s
      have := he.2.1 s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      positivity
    · intro s
      have := hsOf e he.1 s
      simp only [hadef, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact this
  have ha_one : ∀ e ∈ B, a e (sOf e) = 1 := by
    intro e he
    have hM := hMpos e he
    simp only [hadef, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hM.ne'
  have ha_indec : ∀ e ∈ T, Indec Sys.S (a e) := by
    intro e he
    exact (indec_ext hS hL he).smul (inv_pos.2 (hMpos e (mem_extremePoints.1 he).1))
  have hTB : ∀ e ∈ T, e ∈ B := fun e he => (mem_extremePoints.1 he).1
  have ha_np : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ t : ℝ, a e ≠ t • a e' := by
    intro e he e' he' hne' t heq
    apply hne'
    have hMe := hMpos e (hTB e he)
    have hMe' := hMpos e' (hTB e' he')
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, e = κ • e' := by
      refine ⟨M e * t * (M e')⁻¹, ?_⟩
      have h1 : e = M e • a e := by
        simp only [hadef, smul_smul, mul_inv_cancel₀ hMe.ne', one_smul]
      have h2 : a e' = (M e')⁻¹ • e' := rfl
      calc e = M e • a e := h1
        _ = M e • (t • a e') := by rw [heq]
        _ = (M e * t * (M e')⁻¹) • e' := by rw [h2, smul_smul, smul_smul]
    have h2 : κ = 1 := by
      have := (hTB e he).2.2
      rw [hκ] at this
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hTB e' he').2.2, mul_one] at this
      exact this
    rw [hκ, h2, one_smul]
  have hpair : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ s, a e s + a e' s ≤ 1 :=
    fun e he e' he' hne' => pair_le_one Sys H (ha_eff e (hTB e he)) (ha_eff e' (hTB e' he'))
      (sOf e) (sOf e') (ha_one e (hTB e he)) (ha_one e' (hTB e' he')) (ha_indec e he)
      (ha_indec e' he') (ha_np e he e' he' hne')
  have hdelta : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → a e (sOf e') = 0 := by
    intro e he e' he' hne'
    have h1 := hpair e he e' he' hne' (sOf e')
    rw [ha_one e' (hTB e' he')] at h1
    have h2 := (ha_eff e (hTB e he)).2.1 (sOf e')
    simp only [Pi.zero_apply] at h2
    linarith
  -- affine independence of the states `sOf e`
  have hind : AffineIndependent ℝ (fun e : T => (sOf e.1 : E)) := by
    intro t w hw0 hwv j hj
    rw [Finset.weightedVSub_eq_linear_combination t hw0] at hwv
    have hcoord : ∀ i, ∑ e ∈ t, w e * L i (sOf e.1) = 0 := by
      intro i
      have h1 : (L i).linear (∑ e ∈ t, w e • (sOf e.1 : E)) = 0 := by rw [hwv, map_zero]
      rw [map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      have h2 : ∀ v : E, (L i).linear v = L i v - L i 0 := by
        intro v
        have := (L i).linearMap_vsub v 0
        simpa using this
      simp only [h2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul,
        sub_zero] at h1
      exact h1
    have h3 : ∑ e ∈ t, w e * a j.1 (sOf e.1) = w j := by
      rw [Finset.sum_eq_single j]
      · rw [ha_one j.1 (hTB j.1 j.2), mul_one]
      · intro e _ hej
        rw [hdelta j.1 j.2 e.1 e.2 (fun h => hej (Subtype.ext h).symm), mul_zero]
      · intro hjt
        exact absurd hj hjt
    have h4 : ∑ e ∈ t, w e * a j.1 (sOf e.1) = 0 := by
      have h5 : ∀ e : T, a j.1 (sOf e.1) = ∑ i, L i (sOf e.1) * a j.1 (p i) :=
        fun e => rep hS hL (ha_eff j.1 (hTB j.1 j.2)).1 (sOf e.1)
      simp_rw [h5, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      have h6 : ∑ e ∈ t, w e * (L i (sOf e.1) * a j.1 (p i)) =
          (∑ e ∈ t, w e * L i (sOf e.1)) * a j.1 (p i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        ring
      rw [h6, hcoord i, zero_mul]
    linarith
  have hTfin : T.Finite := Set.finite_coe_iff.1 (finite_of_fin_dim_affineIndependent ℝ hind)
  have hconv : convexHull ℝ T = B := by
    have : IsClosed (convexHull ℝ T) := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hTfin).isClosed
    rw [← hKM, this.closure_eq]
  set F := hTfin.toFinset with hFdef
  have hFT : ∀ e, e ∈ F ↔ e ∈ T := fun e => hTfin.mem_toFinset
  -- decomposition of nonnegative affine functions
  have hdec : ∀ f : Sys.S → ℝ, IsAffineOn Sys.S f → 0 ≤ f →
      ∀ s, f s = ∑ e ∈ F, f (sOf e) * a e s := by
    intro f hf hf0 s
    by_cases hsig : ∑ i, f (p i) = 0
    · have hz := eq_zero_of_sig hS hL hf hf0 hsig
      subst hz
      simp
    · set σ := ∑ i, f (p i) with hσ
      have hσpos : 0 < σ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hf0 (p i)) (Ne.symm hsig)
      have hf' : σ⁻¹ • f ∈ B := by
        refine ⟨aff_smul hf _, ?_, ?_⟩
        · intro s
          have := hf0 s
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
          positivity
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hσ]
          exact inv_mul_cancel₀ hσpos.ne'
      rw [← hconv, ← hTfin.coe_toFinset] at hf'
      obtain ⟨c, hc0, hc1, hcf⟩ := Finset.mem_convexHull'.1 hf'
      have hes : ∀ e ∈ F, ∀ s, e s = M e * a e s := by
        intro e he s
        have hM := hMpos e (hTB e ((hFT e).1 he))
        simp only [hadef, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM.ne',
          one_mul]
      have hfeq : ∀ s, f s = ∑ e ∈ F, σ * c e * M e * a e s := by
        intro s
        have h1 := congrFun hcf s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : f s = σ * ∑ e ∈ F, c e * e s := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hσpos.ne', one_mul]
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [hes e he s]
        ring
      have hval : ∀ e' ∈ F, f (sOf e') = σ * c e' * M e' := by
        intro e' he'
        rw [hfeq, Finset.sum_eq_single e']
        · rw [ha_one e' (hTB e' ((hFT e').1 he')), mul_one]
        · intro e he hne'
          rw [hdelta e ((hFT e).1 he) e' ((hFT e').1 he') hne', mul_zero]
        · intro h
          exact absurd he' h
      rw [hfeq s]
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [hval e he]
  have hsum1 : ∀ s, ∑ e ∈ F, a e s = 1 := by
    intro s
    have := hdec 1 (isAffineOn_one _) (fun _ => zero_le_one) s
    simp only [Pi.one_apply, one_mul] at this
    exact this.symm
  -- conclusion
  haveI : Fintype T := hTfin.fintype
  let eqv := Fintype.equivFin T
  refine ⟨Fintype.card T, fun k => (sOf (eqv.symm k).1 : E), ?_, ?_⟩
  · exact hind.comp_embedding eqv.symm.toEmbedding
  · apply Set.Subset.antisymm
    · intro x hx
      set s : Sys.S := ⟨x, hx⟩ with hsdef
      set s' : E := ∑ e ∈ F, a e s • (sOf e : E) with hs'def
      have hw0 : ∀ e ∈ F, 0 ≤ a e s := fun e he =>
        (ha_eff e (hTB e ((hFT e).1 he))).2.1 s
      have hs'S : s' ∈ Sys.S :=
        hS.sum_mem hw0 (hsum1 s) (fun e _ => (sOf e).2)
      have hss' : s = ⟨s', hs'S⟩ := by
        by_contra hne'
        obtain ⟨eff, heff, hneq⟩ := Sys.separated _ _ hne'
        apply hneq
        rw [hdec eff heff.1 heff.2.1 s,
          affine_sum hS heff.1 F (fun e => a e s) sOf hw0 (hsum1 s) ⟨s', hs'S⟩ rfl]
        exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
      have hxs : x = s' := congrArg Subtype.val hss'
      rw [hxs]
      refine (convex_convexHull ℝ _).sum_mem hw0 (hsum1 s) (fun e he => ?_)
      apply subset_convexHull
      exact ⟨eqv ⟨e, (hFT e).1 he⟩, by simp⟩
    · apply convexHull_min _ hS
      rintro _ ⟨k, rfl⟩
      exact (sOf _).2

end Main

end L6

open L6 in
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E)
    (hncl : ¬ IsClassical Sys.S) :
    ∃ A : Fin 3 → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin 3) ∧ IsIntersubjective (effects Sys.S) 1 A ∧
      ¬ IsCompletelyIntersubjective (effects Sys.S) 1 A := by
  by_contra hcon
  push_neg at hcon
  apply hncl
  by_cases hne : Sys.S.Nonempty
  · exact classical_of_H Sys hcon hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, Fin.elim0, affineIndependent_of_subsingleton ℝ _, ?_⟩
    rw [hne, Set.range_eq_empty, convexHull_empty]
