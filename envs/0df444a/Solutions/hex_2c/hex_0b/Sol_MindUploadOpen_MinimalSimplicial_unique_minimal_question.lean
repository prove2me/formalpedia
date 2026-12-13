-- Prove2me | solution 1 for MindUploadOpen.MinimalSimplicial.unique_minimal_question
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:23.274949+00:00
-- url     : https://prove2.me/submissions/04c668f7-3ed0-47ed-977a-f2164f9aeeec

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

namespace T03UMQ

lemma inter_hom {k m : ℕ} {K : Code k} {L : Code m}
    (f : K → L) (hf : IsMorphism K L f) (α β : K) (h : α.1 ∩ β.1 ∈ K) :
    (f ⟨α.1 ∩ β.1, h⟩).1 = (f α).1 ∩ (f β).1 := by
  ext i
  have memiff : ∀ κ : K, κ ∈ f ⁻¹' Trunk L {i} ↔ i ∈ (f κ).1 := by
    intro κ
    simp [Trunk]
  by_cases hT : Trunk L {i} = Set.univ
  · have h1 : ∀ c : L, i ∈ c.1 := fun c => by
      have : c ∈ Trunk L {i} := hT ▸ Set.mem_univ c
      simpa [Trunk] using this
    constructor
    · intro _
      exact Finset.mem_inter.mpr ⟨h1 _, h1 _⟩
    · intro _
      exact h1 _
  · have hP : ProperTrunk L (Trunk L {i}) := ⟨Or.inr ⟨{i}, rfl⟩, hT⟩
    rcases (hf _ hP).1 with h0 | ⟨σ, hσ⟩
    · have hno : ∀ κ : K, i ∉ (f κ).1 := fun κ hi => by
        have := (memiff κ).2 hi
        rw [h0] at this
        exact this
      constructor
      · intro hi
        exact absurd hi (hno _)
      · intro hi
        exact absurd (Finset.mem_inter.mp hi).1 (hno α)
    · have hk : ∀ κ : K, i ∈ (f κ).1 ↔ σ ⊆ κ.1 := by
        intro κ
        rw [← memiff, hσ]
        rfl
      rw [hk, Finset.mem_inter, hk α, hk β]
      exact Finset.subset_inter_iff

lemma empty_hom {k m : ℕ} {K : Code k} {L : Code m}
    (f : K → L) (hf : IsMorphism K L f) (hK : ∅ ∈ K) (hL : ∅ ∈ L) :
    (f ⟨∅, hK⟩).1 = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  have hT : Trunk L {i} ≠ Set.univ := by
    intro h
    have : (⟨∅, hL⟩ : L) ∈ Trunk L {i} := h ▸ Set.mem_univ _
    simp [Trunk] at this
  have hP : ProperTrunk L (Trunk L {i}) := ⟨Or.inr ⟨{i}, rfl⟩, hT⟩
  obtain ⟨h1, h2⟩ := hf _ hP
  have hmem : (⟨∅, hK⟩ : K) ∈ f ⁻¹' Trunk L {i} := by
    simp [Trunk, hi]
  rcases h1 with h0 | ⟨σ, hσ⟩
  · rw [h0] at hmem; exact hmem
  · apply h2
    rw [hσ] at hmem ⊢
    have : σ = ∅ := Finset.subset_empty.mp hmem
    subst this
    ext κ; simp [Trunk]

lemma mono_hom {k m : ℕ} {K : Code k} {L : Code m}
    (f : K → L) (hf : IsMorphism K L f) (α β : K) (h : α.1 ⊆ β.1) :
    (f α).1 ⊆ (f β).1 := by
  have hab : α.1 ∩ β.1 = α.1 := Finset.inter_eq_left.mpr h
  have h2 : α.1 ∩ β.1 ∈ K := by rw [hab]; exact α.2
  have := inter_hom f hf α β h2
  have he : (⟨α.1 ∩ β.1, h2⟩ : K) = α := Subtype.ext hab
  rw [he] at this
  rw [this]
  exact Finset.inter_subset_right

lemma comp_morph {n m k : ℕ} {C : Code n} {D : Code m} {E : Code k}
    (f : C → D) (g : D → E) (hf : IsMorphism C D f) (hg : IsMorphism D E g) :
    IsMorphism C E (g ∘ f) :=
  fun T hT => hf _ (hg T hT)

lemma minor_trans {n m k : ℕ} {C : Code n} {D : Code m} {E : Code k}
    (h1 : IsMinor C D) (h2 : IsMinor D E) : IsMinor C E := by
  obtain ⟨f, hf, hfs⟩ := h1
  obtain ⟨g, hg, hgs⟩ := h2
  exact ⟨f ∘ g, comp_morph g f hg hf, hfs.comp hgs⟩


lemma preimage_univ {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (T : Set β) (h : f ⁻¹' T = Set.univ) : T = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := hf y
  have : x ∈ f ⁻¹' T := by rw [h]; exact Set.mem_univ x
  exact this

lemma le_of_hom_le {k m : ℕ} {K : Code k} {L : Code m} (hKs : IsSimplicial K)
    (h : K → L) (hh : IsMorphism K L h) (hi : Function.Injective h) (ρ σ : K)
    (hle : (h ρ).1 ⊆ (h σ).1) : ρ.1 ⊆ σ.1 := by
  have h2 : ρ.1 ∩ σ.1 ∈ K := hKs ρ.1 ρ.2 _ Finset.inter_subset_left
  have := inter_hom h hh ρ σ h2
  have heq : h ⟨ρ.1 ∩ σ.1, h2⟩ = h ρ := by
    apply Subtype.ext
    rw [this]
    exact Finset.inter_eq_left.mpr hle
  have := congrArg Subtype.val (hi heq)
  simp only at this
  rw [← this]
  exact Finset.inter_subset_right

lemma bij_inv_morph {k m : ℕ} {K : Code k} {L : Code m} (hKs : IsSimplicial K)
    (h : K → L) (hh : IsMorphism K L h) (hb : Function.Bijective h) :
    IsMorphism L K (fun l => (Equiv.ofBijective h hb).symm l) := by
  intro T hT
  obtain ⟨hT1, hT2⟩ := hT
  set g : L → K := fun l => (Equiv.ofBijective h hb).symm l with hg
  have hgs : Function.Surjective g := (Equiv.ofBijective h hb).symm.surjective
  have hhg : ∀ l, h (g l) = l := fun l => (Equiv.ofBijective h hb).apply_symm_apply l
  by_cases hTe : T = ∅
  · subst hTe
    refine ⟨Or.inl (by simp), ?_⟩
    intro hu
    apply hT2
    ext κ
    simp only [Set.mem_empty_iff_false, Set.mem_univ, iff_true]
    have : h κ ∈ (Set.univ : Set L) := Set.mem_univ _
    rw [← hu] at this
    exact this
  · rcases hT1 with h0 | ⟨s, rfl⟩
    · exact absurd h0 hTe
    · obtain ⟨κ, hκ⟩ := Set.nonempty_iff_ne_empty.mpr hTe
      have hsκ : s ⊆ κ.1 := hκ
      have hs : s ∈ K := hKs κ.1 κ.2 s hsκ
      let σ : K := ⟨s, hs⟩
      have hpre : g ⁻¹' Trunk K s = Trunk L (h σ).1 := by
        ext l
        show s ⊆ (g l).1 ↔ (h σ).1 ⊆ l.1
        constructor
        · intro hsl
          have := mono_hom h hh σ (g l) hsl
          rw [hhg] at this
          exact this
        · intro hl
          rw [← hhg l] at hl
          exact le_of_hom_le hKs h hh hb.1 σ (g l) hl
      rw [hpre]
      refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
      intro hu
      apply hT2
      apply preimage_univ g hgs
      rw [hpre, hu]


lemma iso_of_bij {k m : ℕ} {K : Code k} {L : Code m} (hKs : IsSimplicial K)
    (h : K → L) (hh : IsMorphism K L h) (hb : Function.Bijective h) :
    CodeIsomorphic L K :=
  ⟨(Equiv.ofBijective h hb).symm, bij_inv_morph hKs h hh hb, hh⟩

lemma minor_refl {k : ℕ} (K : Code k) : IsMinor K K :=
  ⟨id, fun _ hT => hT, Function.surjective_id⟩

noncomputable def cd {k : ℕ} (L : Code k) : ℕ := @Fintype.card L (Fintype.ofFinite L)

lemma cd_le_of_surj {k m : ℕ} {K : Code k} {L : Code m} (f : K → L)
    (hf : Function.Surjective f) : cd L ≤ cd K := by
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  exact Fintype.card_le_of_surjective f hf

lemma bij_of_surj_cd {k m : ℕ} {K : Code k} {L : Code m} (f : K → L)
    (hf : Function.Surjective f) (h : cd K ≤ cd L) : Function.Bijective f := by
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  exact (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hf, le_antisymm h (Fintype.card_le_of_surjective f hf)⟩

lemma exists_minimal_below {n p : ℕ} (C : Code n) (P : Code p) (hP0 : ∅ ∈ P)
    (hPs : IsSimplicial P) (hCP : IsMinor C P) :
    ∃ (k : ℕ) (L : Code k), IsMinimalSimplicialAbove C L ∧ IsMinor L P := by
  classical
  have hex : ∃ j, ∃ (k : ℕ) (L : Code k), ∅ ∈ L ∧ IsSimplicial L ∧ IsMinor C L ∧
      IsMinor L P ∧ cd L = j :=
    ⟨_, p, P, hP0, hPs, hCP, minor_refl P, rfl⟩
  obtain ⟨k, L, h0, hs, hCL, hLP, hcard⟩ := Nat.find_spec hex
  refine ⟨k, L, ⟨h0, hs, hCL, ?_⟩, hLP⟩
  intro k' L' h0' hs' hCL' hL'L
  have hL'P := minor_trans hL'L hLP
  have hge : Nat.find hex ≤ cd L' :=
    Nat.find_min' hex ⟨k', L', h0', hs', hCL', hL'P, rfl⟩
  obtain ⟨f, hf, hfs⟩ := hL'L
  have hb : Function.Bijective f := bij_of_surj_cd f hfs (by rw [hcard]; exact hge)
  exact (iso_of_bij hs f hf hb)


lemma morph_of_tau {k n : ℕ} {K : Code k} {C : Code n} (τ : Fin n → Finset (Fin k))
    (f : K → C) (hfv : ∀ σ, (f σ).1 = Finset.univ.filter (fun i => τ i ⊆ σ.1))
    (hfs : Function.Surjective f) : IsMorphism K C f := by
  intro T hT
  obtain ⟨hT1, hT2⟩ := hT
  rcases hT1 with rfl | ⟨s, rfl⟩
  · refine ⟨Or.inl (by simp), ?_⟩
    intro hu
    apply hT2
    exact preimage_univ f hfs _ hu
  · have hpre : f ⁻¹' Trunk C s = Trunk K (s.biUnion τ) := by
      ext σ
      show s ⊆ (f σ).1 ↔ s.biUnion τ ⊆ σ.1
      rw [hfv, Finset.biUnion_subset]
      constructor
      · intro h i hi
        have := h hi
        simpa using this
      · intro h i hi
        simpa using h i hi
    rw [hpre]
    refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
    intro hu
    apply hT2
    apply preimage_univ f hfs
    rw [hpre, hu]

lemma minor_of_tau {k n : ℕ} (KF : Finset (Finset (Fin k))) (CF : Finset (Finset (Fin n)))
    (τ : Fin n → Finset (Fin k))
    (hmap : ∀ σ ∈ KF, Finset.univ.filter (fun i => τ i ⊆ σ) ∈ CF)
    (hsurj : ∀ c ∈ CF, ∃ σ ∈ KF, Finset.univ.filter (fun i => τ i ⊆ σ) = c) :
    IsMinor (CF : Set (Finset (Fin n))) (KF : Set (Finset (Fin k))) := by
  let f : ↥(KF : Set (Finset (Fin k))) → ↥(CF : Set (Finset (Fin n))) :=
    fun σ => ⟨Finset.univ.filter (fun i => τ i ⊆ σ.1), Finset.mem_coe.mpr (hmap _ σ.2)⟩
  have hfs : Function.Surjective f := by
    intro c
    obtain ⟨σ, hσ, he⟩ := hsurj c.1 c.2
    exact ⟨⟨σ, Finset.mem_coe.mpr hσ⟩, Subtype.ext he⟩
  exact ⟨f, morph_of_tau τ f (fun _ => rfl) hfs, hfs⟩

def CF : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 2}}
def K0F : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1}, {2}}
def PF : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 2}, {1, 2}}

abbrev Cc : Code 3 := (CF : Set (Finset (Fin 3)))
abbrev K0c : Code 3 := (K0F : Set (Finset (Fin 3)))
abbrev Pc : Code 3 := (PF : Set (Finset (Fin 3)))

lemma C_zero : (∅ : Finset (Fin 3)) ∈ Cc := by simp [Cc, CF]
lemma K0_zero : (∅ : Finset (Fin 3)) ∈ K0c := by simp [K0c, K0F]
lemma P_zero : (∅ : Finset (Fin 3)) ∈ Pc := by simp [Pc, PF]

lemma C_ic : IntersectionComplete Cc := by
  intro a ha b hb
  simp only [Cc, Finset.mem_coe] at ha hb ⊢
  revert a b
  decide

lemma K0_simp : IsSimplicial K0c := by
  intro s hs t hts
  simp only [K0c, Finset.mem_coe] at hs ⊢
  revert s t
  decide

lemma P_simp : IsSimplicial Pc := by
  intro s hs t hts
  simp only [Pc, Finset.mem_coe] at hs ⊢
  revert s t
  decide

def tauK0 : Fin 3 → Finset (Fin 3) := ![{0}, {2}, {0, 1}]
def tauP : Fin 3 → Finset (Fin 3) := ![{1}, {0}, {1, 2}]

lemma C_le_K0 : IsMinor Cc K0c := minor_of_tau K0F CF tauK0 (by decide) (by decide)
lemma C_le_P : IsMinor Cc Pc := minor_of_tau PF CF tauP (by decide) (by decide)


lemma five_le {k : ℕ} (L : Code k) (hL0 : ∅ ∈ L) (hLs : IsSimplicial L)
    (hCL : IsMinor Cc L) : 5 ≤ cd L := by
  classical
  obtain ⟨g, hg, hgs⟩ := hCL
  have memC : ∀ c : Finset (Fin 3), c ∈ CF → c ∈ Cc := fun c h => Finset.mem_coe.mpr h
  obtain ⟨ly, hly⟩ := hgs ⟨{0, 2}, memC _ (by decide)⟩
  obtain ⟨la0, hla0⟩ := hgs ⟨{0}, memC _ (by decide)⟩
  obtain ⟨lb, hlb⟩ := hgs ⟨{1}, memC _ (by decide)⟩
  have hgy : (g ly).1 = {0, 2} := by rw [hly]
  have hga0 : (g la0).1 = {0} := by rw [hla0]
  have hgb : (g lb).1 = {1} := by rw [hlb]
  have hg0 : (g ⟨∅, hL0⟩).1 = ∅ := empty_hom g hg hL0 C_zero
  have hne0 : ∀ l : L, (g l).1 ≠ ∅ → l.1 ≠ ∅ := by
    intro l hl h
    apply hl
    have : l = ⟨∅, hL0⟩ := Subtype.ext h
    rw [this, hg0]
  have hla_mem : la0.1 ∩ ly.1 ∈ L := hLs la0.1 la0.2 _ Finset.inter_subset_left
  set la : L := ⟨la0.1 ∩ ly.1, hla_mem⟩ with hla_def
  have hga : (g la).1 = {0} := by
    rw [hla_def, inter_hom g hg la0 ly hla_mem, hga0, hgy]; decide
  have hsub : la.1 ⊆ ly.1 := Finset.inter_subset_right
  have hne : la.1 ≠ ly.1 := by
    intro h
    have : la = ly := Subtype.ext h
    rw [this, hgy] at hga
    exact absurd hga (by decide)
  obtain ⟨x, hxy, hxa⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hsx : ({x} : Finset (Fin k)) ∈ L := hLs ly.1 ly.2 _ (Finset.singleton_subset_iff.mpr hxy)
  set sx : L := ⟨{x}, hsx⟩ with hsx_def
  have h1 : (g sx).1 ⊆ {0, 2} := by
    rw [← hgy]; exact mono_hom g hg sx ly (Finset.singleton_subset_iff.mpr hxy)
  have h2 : (g sx).1 ∩ {0} = ∅ := by
    have hi : ({x} : Finset (Fin k)) ∩ la.1 = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; exact hxa
    have hm : ({x} : Finset (Fin k)) ∩ la.1 ∈ L := by rw [hi]; exact hL0
    have := inter_hom g hg sx la hm
    rw [hga] at this
    rw [← this]
    have he : (⟨{x} ∩ la.1, hm⟩ : L) = ⟨∅, hL0⟩ := Subtype.ext hi
    rw [he, hg0]
  have hgsx : (g sx).1 = ∅ := by
    have hc : (g sx).1 ∈ CF := Finset.mem_coe.mp (g sx).2
    revert h1 h2 hc
    generalize (g sx).1 = c
    revert c
    decide
  let ψ : L → Option (Finset (Fin 3)) := fun l => if l.1 = ∅ then none else some (g l).1
  letI := Fintype.ofFinite L
  have key : ({none, some ∅, some {0}, some {0, 2}, some {1}} : Finset (Option (Finset (Fin 3))))
      ⊆ Finset.univ.image ψ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨∅, hL0⟩, by simp [ψ]⟩
    · refine ⟨sx, ?_⟩
      have : sx.1 ≠ ∅ := Finset.singleton_ne_empty x
      simp only [ψ, this, if_false, hgsx]
    · refine ⟨la, ?_⟩
      have : la.1 ≠ ∅ := hne0 la (by rw [hga]; decide)
      simp only [ψ, this, if_false, hga]
    · refine ⟨ly, ?_⟩
      have : ly.1 ≠ ∅ := hne0 ly (by rw [hgy]; decide)
      simp only [ψ, this, if_false, hgy]
    · refine ⟨lb, ?_⟩
      have : lb.1 ≠ ∅ := hne0 lb (by rw [hgb]; decide)
      simp only [ψ, this, if_false, hgb]
  have h5 : ({none, some ∅, some {0}, some {0, 2}, some {1}} :
      Finset (Option (Finset (Fin 3)))).card = 5 := by decide
  have hc := Finset.card_le_card key
  have hc2 : (Finset.univ.image ψ).card ≤ Fintype.card L :=
    Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  unfold cd
  omega

lemma cd_K0 : cd K0c = 5 := by
  unfold cd
  have h := (Fintype.card_of_subtype (p := fun x => x ∈ K0c) K0F
    (fun x => Finset.mem_coe.symm)).trans (show K0F.card = 5 by decide)
  convert h

lemma K0_min : IsMinimalSimplicialAbove Cc K0c := by
  refine ⟨K0_zero, K0_simp, C_le_K0, ?_⟩
  intro k L hL0 hLs hCL hLK
  obtain ⟨h, hh, hhs⟩ := hLK
  exact iso_of_bij K0_simp h hh
    (bij_of_surj_cd h hhs (by rw [cd_K0]; exact five_le L hL0 hLs hCL))


def K0L : List (Finset (Fin 3)) := [∅, {0}, {1}, {0, 1}, {2}]

lemma chk : (K0L.all fun X0 => K0L.all fun X1 => K0L.all fun A => K0L.all fun B =>
    !(decide (X0 ⊆ A) && decide (X1 ⊆ B)) ||
    !(K0L.all fun v => decide (v = ∅ ∨ v = X0 ∨ v = X1 ∨ v = A ∩ B ∨ v = A ∨ v = B))) = true := by
  decide

lemma memL : ∀ x ∈ K0F, x ∈ K0L := by decide

lemma memF : ∀ x ∈ K0L, x ∈ K0F := by decide

lemma finite_check : ∀ X0 ∈ K0F, ∀ X1 ∈ K0F, ∀ A ∈ K0F, ∀ B ∈ K0F,
    X0 ⊆ A → X1 ⊆ B →
    ¬ (∀ v ∈ K0F, v = ∅ ∨ v = X0 ∨ v = X1 ∨ v = A ∩ B ∨ v = A ∨ v = B) := by
  intro X0 h0 X1 h1 A hA B hB hX0 hX1 hcov
  have := chk
  simp only [List.all_eq_true] at this
  have h := this X0 (memL _ h0) X1 (memL _ h1) A (memL _ hA) B (memL _ hB)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_false] at h
  rcases h with (h | h) | ⟨v, hv, hv'⟩
  · exact h hX0
  · exact h hX1
  · apply hv'
    simp only [decide_eq_true_eq]
    exact hcov v (memF v hv)

lemma no_surj_P_K0 (f : Pc → K0c) (hf : IsMorphism Pc K0c f)
    (hfs : Function.Surjective f) : False := by
  have mP : ∀ s, s ∈ PF → s ∈ Pc := fun s h => Finset.mem_coe.mpr h
  let ee : Pc := ⟨∅, P_zero⟩
  let e0 : Pc := ⟨{0}, mP _ (by decide)⟩
  let e1 : Pc := ⟨{1}, mP _ (by decide)⟩
  let e2 : Pc := ⟨{2}, mP _ (by decide)⟩
  let e02 : Pc := ⟨{0, 2}, mP _ (by decide)⟩
  let e12 : Pc := ⟨{1, 2}, mP _ (by decide)⟩
  have hint : ∀ (α β γ : Pc), α.1 ∩ β.1 = γ.1 → (f γ).1 = (f α).1 ∩ (f β).1 := by
    intro α β γ h
    have hm : α.1 ∩ β.1 ∈ Pc := by rw [h]; exact γ.2
    have := inter_hom f hf α β hm
    rw [← this]
    have : γ = ⟨α.1 ∩ β.1, hm⟩ := Subtype.ext h.symm
    rw [this]
  have hee : (f ee).1 = ∅ := empty_hom f hf P_zero K0_zero
  have hD : (f e2).1 = (f e02).1 ∩ (f e12).1 :=
    hint e02 e12 e2 (show ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} by decide)
  have hX0A : (f e0).1 ⊆ (f e02).1 :=
    mono_hom f hf e0 e02 (show ({0} : Finset (Fin 3)) ⊆ {0, 2} by decide)
  have hX1B : (f e1).1 ⊆ (f e12).1 :=
    mono_hom f hf e1 e12 (show ({1} : Finset (Fin 3)) ⊆ {1, 2} by decide)
  have hcov : ∀ v ∈ K0F, v = ∅ ∨ v = (f e0).1 ∨ v = (f e1).1 ∨
      v = (f e02).1 ∩ (f e12).1 ∨ v = (f e02).1 ∨ v = (f e12).1 := by
    intro v hv
    obtain ⟨ρ, hρ⟩ := hfs ⟨v, Finset.mem_coe.mpr hv⟩
    have hv' : (f ρ).1 = v := by rw [hρ]
    have hρm : ρ.1 ∈ PF := Finset.mem_coe.mp ρ.2
    simp only [PF, Finset.mem_insert, Finset.mem_singleton] at hρm
    rw [← hD, ← hv']
    rcases hρm with h | h | h | h | h | h
    · left; rw [show ρ = ee from Subtype.ext h, hee]
    · right; left; rw [show ρ = e0 from Subtype.ext h]
    · right; right; left; rw [show ρ = e1 from Subtype.ext h]
    · right; right; right; left; rw [show ρ = e2 from Subtype.ext h]
    · right; right; right; right; left; rw [show ρ = e02 from Subtype.ext h]
    · right; right; right; right; right; rw [show ρ = e12 from Subtype.ext h]
  exact finite_check _ (Finset.mem_coe.mp (f e0).2) _ (Finset.mem_coe.mp (f e1).2)
    _ (Finset.mem_coe.mp (f e02).2) _ (Finset.mem_coe.mp (f e12).2)
    hX0A hX1B hcov

end T03UMQ

theorem solution : ¬ (∀ (n : ℕ) (C : Code n), ∅ ∈ C → IntersectionComplete C →
    ∃ (m : ℕ) (K : Code m),
      IsMinimalSimplicialAbove C K ∧
      ∀ (k : ℕ) (L : Code k),
        IsMinimalSimplicialAbove C L → CodeIsomorphic L K) := by
  intro H
  obtain ⟨m, K, _, huniq⟩ := H 3 T03UMQ.Cc T03UMQ.C_zero T03UMQ.C_ic
  obtain ⟨k1, L1, hL1min, hL1P⟩ :=
    T03UMQ.exists_minimal_below T03UMQ.Cc T03UMQ.Pc T03UMQ.P_zero T03UMQ.P_simp T03UMQ.C_le_P
  obtain ⟨e0, _, he0'⟩ := huniq _ T03UMQ.K0c T03UMQ.K0_min
  obtain ⟨e1, he1, _⟩ := huniq _ L1 hL1min
  obtain ⟨h, hh, hhs⟩ := hL1P
  have hm1 := T03UMQ.comp_morph h (fun l => e1 l) hh he1
  have hm2 := T03UMQ.comp_morph _ (fun d => e0.symm d) hm1 he0'
  exact T03UMQ.no_surj_P_K0 _ hm2
    (e0.symm.surjective.comp (e1.surjective.comp hhs))
