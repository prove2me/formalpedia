-- Prove2me | solution 1 for KingmanSubadditive.Ulam.field_good_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:15.16036+00:00
-- url     : https://prove2.me/submissions/8694723f-0fba-4833-979f-af00cab1e24c

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

open KingmanSubadditive.Ulam

namespace FGSaux

/-- The configuration with occupied cells `(f i, g (σ i))`. -/
def cfg {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n)) : GridConfig W :=
  fun c => decide (∃ i, f i = c.1 ∧ g (σ i) = c.2)

lemma cfg_true {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n)) (c : Fin W × Fin W) :
    cfg f g σ c = true ↔ ∃ i, f i = c.1 ∧ g (σ i) = c.2 := by
  simp [cfg]

lemma occ_eq {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun c => cfg f g σ c = true)) =
      Finset.univ.image (fun i => (f i, g (σ i))) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cfg_true]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, Prod.ext h1 h2⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl, rfl⟩

lemma numOcc_cfg {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n))
    (hf : Function.Injective f) : numOcc (cfg f g σ) = n := by
  unfold numOcc
  rw [occ_eq, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact hf (congrArg Prod.fst h)

lemma good_cfg {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n))
    (hf : Function.Injective f) (hg : Function.Injective g) : IsGoodConfig (cfg f g σ) := by
  intro a b ha hb hab
  rw [cfg_true] at ha hb
  obtain ⟨i, hi1, hi2⟩ := ha
  obtain ⟨j, hj1, hj2⟩ := hb
  have hij : i ≠ j := by
    rintro rfl
    exact hab (Prod.ext (hi1.symm.trans hj1) (hi2.symm.trans hj2))
  refine ⟨?_, ?_⟩
  · rw [← hi1, ← hj1]; exact fun h => hij (hf h)
  · rw [← hi2, ← hj2]; exact fun h => hij (σ.injective (hg h))

lemma weight_eq {W : ℕ} (p : ℝ) (ω : GridConfig W) :
    fieldWeight p ω = p ^ numOcc ω * (1 - p) ^ (W * W - numOcc ω) := by
  unfold fieldWeight numOcc
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 1
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin W × Fin W)))
    (fun c => ω c = true)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  congr 1
  omega

lemma fieldLIS_cfg {W n : ℕ} (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n))
    (hf : StrictMono f) (hg : StrictMono g) : fieldLIS (cfg f g σ) = lis σ := by
  classical
  set φ : Fin n → Fin W × Fin W := fun i => (f i, g (σ i)) with hφ
  have φinj : Function.Injective φ := fun i j h => hf.injective (congrArg Prod.fst h)
  apply le_antisymm
  · unfold fieldLIS
    apply Finset.sup_le
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨_, hTocc, hTch⟩ := hT
    set s : Finset (Fin n) := Finset.univ.filter (fun i => φ i ∈ T) with hs
    have hTs : T = s.image φ := by
      ext c
      constructor
      · intro hc
        obtain ⟨i, h1, h2⟩ := (cfg_true f g σ c).1 (hTocc c hc)
        have : φ i = c := Prod.ext h1 h2
        rw [Finset.mem_image]
        exact ⟨i, by rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, this ▸ hc⟩, this⟩
      · intro hc
        rw [Finset.mem_image] at hc
        obtain ⟨i, hi, rfl⟩ := hc
        rw [hs, Finset.mem_filter] at hi
        exact hi.2
    have hasc : IsAscendingOn σ s := by
      intro i hi j hj hij
      rw [hs, Finset.mem_filter] at hi hj
      have hne : φ i ≠ φ j := fun h => (ne_of_lt hij) (φinj h)
      rcases hTch _ hi.2 _ hj.2 hne with h | h
      · exact hg.lt_iff_lt.1 h.2
      · exact absurd h.1 (not_lt.2 (hf.monotone hij.le))
    calc T.card = (s.image φ).card := by rw [← hTs]
      _ ≤ s.card := Finset.card_image_le
      _ ≤ lis σ := by
        unfold lis
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hasc⟩)
  · unfold lis
    apply Finset.sup_le
    intro s hs
    rw [Finset.mem_filter] at hs
    have hasc := hs.2
    have hcard : (s.image φ).card = s.card := Finset.card_image_of_injective _ φinj
    rw [← hcard]
    unfold fieldLIS
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨i, _, rfl⟩ := hc
      exact (cfg_true f g σ _).2 ⟨i, rfl, rfl⟩
    · intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      have hij : i ≠ j := fun h => hab (h ▸ rfl)
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ⟨hf h, hg (hasc i hi j hj h)⟩
      · exact Or.inr ⟨hf h, hg (hasc j hj i hi h)⟩

/-- Surjectivity: every good configuration with `n` points comes from some `(f, g, σ)`. -/
lemma cfg_surj {W n : ℕ} (ω : GridConfig W) (hgood : IsGoodConfig ω) (hn : numOcc ω = n) :
    ∃ (f g : Fin n → Fin W) (σ : Equiv.Perm (Fin n)), StrictMono f ∧ StrictMono g ∧
      cfg f g σ = ω := by
  classical
  set O : Finset (Fin W × Fin W) := Finset.univ.filter (fun c => ω c = true) with hOdef
  have hO : O.card = n := hn
  have memO : ∀ c, c ∈ O ↔ ω c = true := by intro c; simp [hOdef]
  have row_inj : ∀ a ∈ O, ∀ b ∈ O, a.1 = b.1 → a = b := by
    intro a ha b hb h
    by_contra hne
    exact (hgood a b ((memO a).1 ha) ((memO b).1 hb) hne).1 h
  have col_inj : ∀ a ∈ O, ∀ b ∈ O, a.2 = b.2 → a = b := by
    intro a ha b hb h
    by_contra hne
    exact (hgood a b ((memO a).1 ha) ((memO b).1 hb) hne).2 h
  set R := O.image Prod.fst with hRdef
  set C := O.image Prod.snd with hCdef
  have hR : R.card = n := by
    rw [hRdef, Finset.card_image_of_injOn (fun a ha b hb h => row_inj a ha b hb h), hO]
  have hC : C.card = n := by
    rw [hCdef, Finset.card_image_of_injOn (fun a ha b hb h => col_inj a ha b hb h), hO]
  let f : Fin n → Fin W := fun i => R.orderEmbOfFin hR i
  let g : Fin n → Fin W := fun i => C.orderEmbOfFin hC i
  have hf : StrictMono f := (R.orderEmbOfFin hR).strictMono
  have hg : StrictMono g := (C.orderEmbOfFin hC).strictMono
  have hrow : ∀ i : Fin n, ∃ o ∈ O, o.1 = f i := by
    intro i
    have := R.orderEmbOfFin_mem hR i
    exact Finset.mem_image.1 this
  choose cell hcellO hcell1 using hrow
  have hcol : ∀ i : Fin n, ∃ j, g j = (cell i).2 := by
    intro i
    have hm : (cell i).2 ∈ C := by
      rw [hCdef, Finset.mem_image]; exact ⟨cell i, hcellO i, rfl⟩
    have : (cell i).2 ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hm
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  choose σf hσf using hcol
  have σinj : Function.Injective σf := by
    intro i j h
    have h2 : (cell i).2 = (cell j).2 := by rw [← hσf i, ← hσf j, h]
    have h3 := col_inj _ (hcellO i) _ (hcellO j) h2
    have h4 : f i = f j := by rw [← hcell1 i, ← hcell1 j, h3]
    exact hf.injective h4
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp σinj)
  refine ⟨f, g, σ, hf, hg, ?_⟩
  funext c
  apply Bool.eq_iff_iff.mpr
  rw [cfg_true]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hci : cell i = c := by
      apply Prod.ext
      · rw [hcell1 i, h1]
      · rw [← h2]; exact (hσf i).symm
    rw [← hci]; exact (memO _).1 (hcellO i)
  · intro hc
    have hcO : c ∈ O := (memO c).2 hc
    have hc1 : c.1 ∈ Set.range (R.orderEmbOfFin hR) := by
      rw [Finset.range_orderEmbOfFin, hRdef, Finset.mem_coe, Finset.mem_image]
      exact ⟨c, hcO, rfl⟩
    obtain ⟨i, hi⟩ := hc1
    refine ⟨i, hi, ?_⟩
    have hce : cell i = c := row_inj _ (hcellO i) _ hcO (by rw [hcell1 i]; exact hi)
    show g (σf i) = c.2
    rw [hσf i, hce]

lemma cfg_inj {W n : ℕ} (f1 g1 f2 g2 : Fin n → Fin W) (σ1 σ2 : Equiv.Perm (Fin n))
    (hf1 : StrictMono f1) (hg1 : StrictMono g1) (hf2 : StrictMono f2) (hg2 : StrictMono g2)
    (h : cfg f1 g1 σ1 = cfg f2 g2 σ2) : f1 = f2 ∧ g1 = g2 ∧ σ1 = σ2 := by
  have occ : ∀ i, ∃ j, f2 j = f1 i ∧ g2 (σ2 j) = g1 (σ1 i) := by
    intro i
    have : cfg f1 g1 σ1 (f1 i, g1 (σ1 i)) = true := (cfg_true _ _ _ _).2 ⟨i, rfl, rfl⟩
    rw [h, cfg_true] at this
    exact this
  have occ' : ∀ i, ∃ j, f1 j = f2 i ∧ g1 (σ1 j) = g2 (σ2 i) := by
    intro i
    have : cfg f2 g2 σ2 (f2 i, g2 (σ2 i)) = true := (cfg_true _ _ _ _).2 ⟨i, rfl, rfl⟩
    rw [← h, cfg_true] at this
    exact this
  have hf : f1 = f2 := by
    rw [← hf1.range_inj hf2]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, _⟩ := occ i
      exact ⟨j, hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, _⟩ := occ' i
      exact ⟨j, hj⟩
  have hg : g1 = g2 := by
    rw [← hg1.range_inj hg2]
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨j, _, hj⟩ := occ (σ1.symm k)
      rw [Equiv.apply_symm_apply] at hj
      exact ⟨σ2 j, hj⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨j, _, hj⟩ := occ' (σ2.symm k)
      rw [Equiv.apply_symm_apply] at hj
      exact ⟨σ1 j, hj⟩
  refine ⟨hf, hg, ?_⟩
  ext i
  obtain ⟨j, hj1, hj2⟩ := occ i
  rw [← hf] at hj1
  have hji : j = i := hf1.injective hj1
  subst hji
  rw [← hg] at hj2
  exact congrArg Fin.val (hg1.injective hj2).symm

end FGSaux

open FGSaux in
theorem solution (W : ℕ) (p : ℝ) :
    fieldExp W p (fun ω => if IsGoodConfig ω then (fieldLIS ω : ℝ) else 0) =
      fieldExp W p (fun ω => if IsGoodConfig ω then avgLis (numOcc ω) else 0) := by
  classical
  have transfer : ∀ (n : ℕ) (F : GridConfig W → ℝ),
      ∑ ω ∈ Finset.univ.filter (fun ω : GridConfig W => IsGoodConfig ω ∧ numOcc ω = n), F ω =
        ∑ t ∈ (Finset.univ.filter (fun f : Fin n → Fin W => StrictMono f)) ×ˢ
          ((Finset.univ.filter (fun g : Fin n → Fin W => StrictMono g)) ×ˢ
            (Finset.univ : Finset (Equiv.Perm (Fin n)))), F (cfg t.1 t.2.1 t.2.2) := by
    intro n F
    symm
    apply Finset.sum_bij (fun t _ => cfg t.1 t.2.1 t.2.2)
    · intro t ht
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨good_cfg _ _ _ ht.1.injective ht.2.1.injective, numOcc_cfg _ _ _ ht.1.injective⟩
    · intro t1 ht1 t2 ht2 h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      obtain ⟨e1, e2, e3⟩ := cfg_inj _ _ _ _ _ _ ht1.1 ht1.2.1 ht2.1 ht2.2.1 h
      obtain ⟨a, b, c⟩ := t1
      obtain ⟨a', b', c'⟩ := t2
      simp only at e1 e2 e3
      subst e1 e2 e3
      rfl
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨f, g, σ, hf, hg, hcfg⟩ := cfg_surj ω hω.1 hω.2
      refine ⟨(f, g, σ), ?_, hcfg⟩
      simp [hf, hg]
    · intro t _
      rfl
  have split : ∀ F : GridConfig W → ℝ,
      fieldExp W p (fun ω => if IsGoodConfig ω then F ω else 0) =
        ∑ n ∈ Finset.range (W * W + 1),
          ∑ ω ∈ Finset.univ.filter (fun ω : GridConfig W => IsGoodConfig ω ∧ numOcc ω = n),
            fieldWeight p ω * F ω := by
    intro F
    unfold fieldExp
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : GridConfig W => numOcc ω)
      (t := Finset.range (W * W + 1))]
    · apply Finset.sum_congr rfl
      intro n _
      rw [Finset.filter_filter]
    · intro ω _
      rw [Finset.mem_range]
      have : numOcc ω ≤ W * W := by
        unfold numOcc
        have := Finset.card_le_univ (Finset.univ.filter (fun c : Fin W × Fin W => ω c = true))
        simpa using this
      omega
  rw [split, split]
  apply Finset.sum_congr rfl
  intro n _
  rw [transfer, transfer]
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
  have e1 : ∀ σ : Equiv.Perm (Fin n), fieldWeight p (cfg f g σ) * (fieldLIS (cfg f g σ) : ℝ) =
      p ^ n * (1 - p) ^ (W * W - n) * (lis σ : ℝ) := by
    intro σ
    rw [weight_eq, numOcc_cfg _ _ _ hf.injective, fieldLIS_cfg _ _ _ hf hg]
  have e2 : ∀ σ : Equiv.Perm (Fin n), fieldWeight p (cfg f g σ) * avgLis (numOcc (cfg f g σ)) =
      p ^ n * (1 - p) ^ (W * W - n) * avgLis n := by
    intro σ
    rw [weight_eq, numOcc_cfg _ _ _ hf.injective]
  simp only [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  unfold avgLis
  have : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp
