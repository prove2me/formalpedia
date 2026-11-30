-- Prove2me | Definitions.hex_bc.hex_99.Def_KCF_BSB_1
-- name    : KCF_BSB_1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:44:14.140311+00:00
-- url     : https://prove2.me/theorems/bc99c40f-39ae-4134-aee3-57f6b32c2325
-- title:
--   List bootstrap (Theorem 5.1), part 1: RAM encodings, two-block call setup and star-constellation primitives
-- statement:
--   Part 1 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2). This part contains the RAM-level encodings of list instances and of two-block pairs $(I,Q)$ used by Algorithm 2, the calling conventions for the seed, low-degree and two-block subroutines, and the first register-level primitives with their Hoare triples and costs.
--
--   Together the eight parts prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_3a.hex_51.Def_KCF_C38X1
import Definitions.hex_06.hex_12.Def_KCF_PT_E

section
open Classical

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def colSet (I : ListInstance) : Finset ℕ := (Finset.range I.n).biUnion (LN I)

noncomputable def rk (I : ListInstance) (c : ℕ) : ℕ := ((colSet I).filter (· < c)).card

noncomputable def DC (I : ListInstance) : ℕ := (colSet I).card

theorem mem_colSet (I : ListInstance) (v c : ℕ) (h : c ∈ LN I v) : c ∈ colSet I := by
  unfold colSet
  rw [Finset.mem_biUnion]
  refine ⟨v, ?_, h⟩
  by_contra hv
  rw [LN_ge I v (by simp at hv; omega)] at h
  simp at h

theorem rk_lt (I : ListInstance) (c c' : ℕ) (hc : c ∈ colSet I) (h : c < c') :
    rk I c < rk I c' := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · have : c ∈ (colSet I).filter (· < c') := by simp [hc, h]
    have := hs this
    simp at this

theorem rk_le_self (I : ListInstance) (c : ℕ) : rk I c ≤ c := by
  unfold rk
  calc ((colSet I).filter (· < c)).card ≤ (Finset.range c).card := by
        apply Finset.card_le_card
        intro x hx; simp only [Finset.mem_filter] at hx; simp [hx.2]
    _ = c := Finset.card_range c

theorem rk_lt_DC (I : ListInstance) (c : ℕ) (hc : c ∈ colSet I) : rk I c < DC I := by
  unfold rk DC
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hs => ?_⟩
  have := hs hc
  simp at this

theorem rk_inj (I : ListInstance) (c c' : ℕ) (hc : c ∈ colSet I) (hc' : c' ∈ colSet I)
    (h : rk I c = rk I c') : c = c' := by
  rcases lt_trichotomy c c' with hl | hl | hl
  · exact absurd h (ne_of_lt (rk_lt I c c' hc hl))
  · exact hl
  · exact absurd h.symm (ne_of_lt (rk_lt I c' c hc' hl))

noncomputable def renI (I : ListInstance) : ListInstance :=
  ⟨I.n, I.G, fun v => (I.L v).image (rk I)⟩

theorem renI_n (I : ListInstance) : (renI I).n = I.n := rfl

theorem LN_renI (I : ListInstance) (v : ℕ) : LN (renI I) v = (LN I v).image (rk I) := by
  unfold LN renI
  by_cases h : v < I.n
  · simp [h]
  · simp [h]

theorem sort_image_mono (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
    intro a ha b hb h
    rcases lt_trichotomy a b with hl | hl | hl
    · exact absurd h (ne_of_lt (hf a ha b hb hl))
    · exact hl
    · exact absurd h.symm (ne_of_lt (hf b hb a ha hl))
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
  · rw [List.pairwise_map]
    have hs := Finset.sortedLT_sort s
    have hp : List.Pairwise (· < ·) (s.sort (· ≤ ·)) := hs.pairwise
    refine hp.imp_of_mem ?_
    intro a b ha hb hab
    rw [Finset.mem_sort] at ha hb
    exact le_of_lt (hf a ha b hb hab)
  · have hnd : ((s.sort (· ≤ ·)).map f).Nodup := by
      rw [List.nodup_map_iff_inj_on (Finset.sort_nodup _ _)]
      intro a ha b hb h
      rw [Finset.mem_sort] at ha hb
      exact hinj a ha b hb h
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr
    intro a
    simp [Finset.mem_sort]

theorem LN_sub_colSet (I : ListInstance) (v : ℕ) : ∀ c ∈ LN I v, c ∈ colSet I :=
  fun c hc => mem_colSet I v c hc

theorem sort_renI (I : ListInstance) (v : ℕ) :
    (LN (renI I) v).sort (· ≤ ·) = ((LN I v).sort (· ≤ ·)).map (rk I) := by
  rw [LN_renI]
  apply sort_image_mono
  intro a ha b _ hab
  exact rk_lt I a b (LN_sub_colSet I v a ha) hab

theorem szN_renI (I : ListInstance) (v : ℕ) : szN (renI I) v = szN I v := by
  unfold szN
  rw [← Finset.length_sort (· ≤ ·), sort_renI, List.length_map, Finset.length_sort]

theorem colN_renI (I : ListInstance) (v t : ℕ) (ht : t < szN I v) :
    colN (renI I) v t = rk I (colN I v t) := by
  unfold colN
  rw [sort_renI]
  have hl : t < ((LN I v).sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact ht
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl), List.getD_eq_getElem _ _ hl,
    List.getElem_map]

theorem offN_renI (I : ListInstance) (v : ℕ) : offN (renI I) v = offN I v := by
  unfold offN
  simp only [renI_n, szN_renI]

theorem encList_renI_length (I : ListInstance) : (encList (renI I)).length = (encList I).length := by
  rw [encList_length, encList_length, renI_n, offN_renI]

theorem colN_mem' (I : ListInstance) (v k : ℕ) (hk : k < szN I v) : colN I v k ∈ LN I v :=
  (mem_LN_iff I v _).2 ⟨k, hk, rfl⟩

theorem colN_colSet (I : ListInstance) (v k : ℕ) (hk : k < szN I v) : colN I v k ∈ colSet I :=
  mem_colSet I v _ (colN_mem' I v k hk)

theorem L_renI (I : ListInstance) (v : Fin I.n) : (renI I).L v = (I.L v).image (rk I) := rfl

theorem L_sub_colSet (I : ListInstance) (v : Fin I.n) (c : ℕ) (h : c ∈ I.L v) : c ∈ colSet I :=
  mem_colSet I v c (by rw [LN_fin]; exact h)

theorem colorable_renI (I : ListInstance) : ListColorable (renI I) ↔ ListColorable I := by
  constructor
  · rintro ⟨c, hc1, hc2⟩
    have hex : ∀ v : Fin I.n, ∃ a ∈ I.L v, rk I a = c v := by
      intro v
      have := hc1 v
      rw [show (renI I).L v = (I.L v).image (rk I) from rfl, Finset.mem_image] at this
      exact this
    choose f hf1 hf2 using hex
    refine ⟨f, hf1, fun u v huv he => ?_⟩
    apply hc2 u v huv
    rw [← hf2 u, ← hf2 v, he]
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨fun v => rk I (c v), fun v => ?_, fun u v huv he => ?_⟩
    · show rk I (c v) ∈ (I.L v).image (rk I)
      exact Finset.mem_image_of_mem _ (hc1 v)
    · exact hc2 u v huv (rk_inj I _ _ (L_sub_colSet I u _ (hc1 u)) (L_sub_colSet I v _ (hc1 v)) he)

theorem card_renI (I : ListInstance) (v : Fin I.n) : ((renI I).L v).card = (I.L v).card := by
  rw [L_renI]
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  exact rk_inj I a b (L_sub_colSet I v a ha) (L_sub_colSet I v b hb) h

theorem maxList_renI (k : ℕ) (I : ListInstance) : MaxListLE k (renI I) ↔ MaxListLE k I := by
  unfold MaxListLE
  constructor
  · intro h v; rw [← card_renI]; exact h v
  · intro h v
    calc ((renI I).L v).card = (I.L v).card := card_renI I v
      _ ≤ k := h v

theorem cnt_renI (I : ListInstance) (w : Fin I.n → ℕ) (hw : ∀ u, w u ∈ I.L u) (v : Fin I.n)
    (col : ℕ) (hcol : col ∈ colSet I) :
    (Finset.univ.filter fun u : Fin I.n => I.G.Adj v u ∧ rk I (w u) = rk I col).card =
      (Finset.univ.filter fun u : Fin I.n => I.G.Adj v u ∧ w u = col).card := by
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, rk_inj I _ _ (L_sub_colSet I u _ (hw u)) hcol h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩

theorem isBad_renI (k Δ₁ : ℕ) (I : ListInstance) (w : Fin I.n → ℕ) (hw : ∀ u, w u ∈ I.L u)
    (v : Fin I.n) :
    IsBad k Δ₁ (renI I) (fun u => rk I (w u)) v ↔ IsBad k Δ₁ I w v := by
  change (((renI I).L v).card = k ∧ ∀ col ∈ (I.L v).image (rk I),
      (Finset.univ.filter fun u : Fin I.n => I.G.Adj v u ∧ rk I (w u) = col).card ≤ Δ₁) ↔ _
  unfold IsBad IsActive
  rw [card_renI]
  apply and_congr_right
  intro _
  constructor
  · intro h col hcol
    have := h (rk I col) (Finset.mem_image_of_mem _ hcol)
    rwa [cnt_renI I w hw v col (L_sub_colSet I v _ hcol)] at this
  · intro h col hcol
    rw [Finset.mem_image] at hcol
    obtain ⟨a, ha, rfl⟩ := hcol
    rw [cnt_renI I w hw v a (L_sub_colSet I v _ ha)]
    exact h a ha

theorem badCount_renI (k Δ₁ : ℕ) (I : ListInstance) (w : Fin I.n → ℕ) (hw : ∀ u, w u ∈ I.L u) :
    badCount k Δ₁ (renI I) (fun u => rk I (w u)) = badCount k Δ₁ I w := by
  change (Finset.univ.filter fun v : Fin I.n => IsBad k Δ₁ (renI I) (fun u => rk I (w u)) v).card = _
  unfold badCount
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isBad_renI k Δ₁ I w hw v

theorem enc_renI_prefix (I : ListInstance) (j : ℕ) (hj : j < 1 + I.n * I.n) :
    (encList (renI I)).getD j 0 = (encList I).getD j 0 := by
  rw [encList_eq, encList_eq]
  have h2 : (renI I).n = I.n := rfl
  rw [List.getD_append _ _ _ _ (by simp only [List.length_cons, length_adjBits]; rw [h2]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_cons, length_adjBits]; omega)]
  rfl

theorem enc_renI_size (I : ListInstance) (v : ℕ) (hv : v < I.n) :
    (encList (renI I)).getD (offN I v) 0 = (encList I).getD (offN I v) 0 := by
  have h1 := encList_size (renI I) v hv
  have h2 := encList_size I v hv
  rw [offN_renI] at h1
  rw [h1, h2, szN_renI]

theorem enc_renI_col (I : ListInstance) (v t : ℕ) (hv : v < I.n) (ht : t < szN I v) :
    (encList (renI I)).getD (offN I v + 1 + t) 0 = rk I (colN I v t) := by
  rw [← offN_renI, encList_col (renI I) v t hv (by rw [szN_renI]; exact ht), colN_renI I v t ht]

theorem colSet_iff (I : ListInstance) (c : ℕ) : c ∈ colSet I ↔ ∃ e < NE I, val I e = c := by
  constructor
  · intro h
    unfold colSet at h
    rw [Finset.mem_biUnion] at h
    obtain ⟨v, _, hv⟩ := h
    obtain ⟨e, he, h1, _⟩ := exists_idx I c v hv
    exact ⟨e, he, h1⟩
  · rintro ⟨e, he, rfl⟩
    exact mem_colSet I _ _ (val_mem I e he)

noncomputable def firstSet (I : ListInstance) : Finset ℕ := (Finset.range (NE I)).filter (IsFirst I)

theorem rk_eq_first (I : ListInstance) (c : ℕ) :
    rk I c = ((firstSet I).filter (fun e => val I e < c)).card := by
  unfold rk firstSet
  symm
  apply Finset.card_bij (fun e _ => val I e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    simp only [Finset.mem_filter]
    exact ⟨(colSet_iff I _).2 ⟨e, he.1.1, rfl⟩, he.2⟩
  · intro e he e' he' h
    simp only [Finset.mem_filter, Finset.mem_range] at he he'
    exact first_unique I e e' he.1.2 he'.1.2 h
  · intro b hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨e, he, hf, hv⟩ := exists_first I b ((colSet_iff I b).1 hb.1)
    refine ⟨e, ?_, hv⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨he, hf⟩, by rw [hv]; exact hb.2⟩

theorem DC_eq_first (I : ListInstance) : DC I = (firstSet I).card := by
  unfold DC firstSet
  symm
  apply Finset.card_bij (fun e _ => val I e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    exact (colSet_iff I _).2 ⟨e, he.1, rfl⟩
  · intro e he e' he' h
    simp only [Finset.mem_filter, Finset.mem_range] at he he'
    exact first_unique I e e' he.2 he'.2 h
  · intro b hb
    obtain ⟨e, he, hf, hv⟩ := exists_first I b ((colSet_iff I b).1 hb)
    exact ⟨e, by simp [he, hf], hv⟩

end KColoringFaster.ListBootstrap.BS
end

section
open Classical

namespace KColoringFaster.RAM
open CongruencyTU

theorem PSHT.coin {W : ℕ} (i : ℕ) (hi : 16 ≤ i) (hW : 1 ≤ W) (P : (ℕ → ℤ) → Prop)
    (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f) :
    PSHT W (.coin i) P (fun σ => ∃ σ0, P σ0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ0 i z)
      f (fun σ => (f (Function.update σ i 1) + f (Function.update σ i 0)) / 2) 1 2 := by
  let Q1 : (ℕ → ℤ) → Prop := fun r => ∃ r0, Lift P r0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧
    r = Function.update r0 0 z
  let f1 : (ℕ → ℤ) → ℝ := fun r => f (Function.update r i (r 0))
  have h1 := PT.coin 0 (Lift P) f1 hW
  have h2 : PT W (.op (.copy i 0)) Q1
      (Lift fun σ => ∃ σ0, P σ0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ0 i z) f f1 0 1 := by
    apply PT.of_HT
    rintro r0 ⟨ra, ⟨σa, hP, hA⟩, z, hz, rfl⟩
    apply HT.op (by rfl)
    · rintro r rfl
      refine ⟨⟨Function.update σa i z, ⟨σa, hP, z, hz, rfl⟩, fun j hj => ?_⟩, le_rfl⟩
      simp only [HT.regOp, Function.update_apply]
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, if_false, show j ≠ 0 by omega]; exact hA j hj
    · rintro r rfl hb
      exact allBnd_regOp_auto _ _ hb (Or.inl ⟨_, _, rfl⟩)
  have := PT.seq h1 h2
  unfold PSHT
  refine PT.mono this (fun r h => h) (fun r h => h) (fun r _ => le_rfl) ?_ le_rfl
  rintro r _
  have e : ∀ z : ℤ, f (Function.update r i z) = f1 (Function.update r 0 z) := by
    intro z
    simp only [f1, Function.update_self]
    apply hf
    intro j hj
    simp only [Function.update_apply]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, if_false, show j ≠ 0 by omega]
  rw [e 1, e 0]

end KColoringFaster.RAM

namespace KColoringFaster.RAM
open CongruencyTU

theorem inv16_upd {f : (ℕ → ℤ) → ℝ} (hf : Inv16 f) (i : ℕ) (z : ℤ) :
    Inv16 (fun σ => f (Function.update σ i z)) := fun r r' hA => hf _ _ (fun a ha => by
  simp only [Function.update_apply]; split_ifs
  · rfl
  · exact hA a ha)

theorem inv16_avg2 {f : (ℕ → ℤ) → ℝ} (hf : Inv16 f) (i : ℕ) :
    Inv16 (fun σ => (f (Function.update σ i 1) + f (Function.update σ i 0)) / 2) := fun r r' hA => by
  have e1 := inv16_upd hf i 1 r r' hA
  have e0 := inv16_upd hf i 0 r r' hA
  simp only at e1 e0 ⊢; rw [e1, e0]

def SAMPB (xr cr jr nr : ℕ) : PS :=
  .seq (.st (.asg xr (.c 0)))
    (PS.forL jr (.v nr) (.seq (.coin cr) (.st (.asg xr (.add (.mul (.v xr) (.c 2)) (.v cr))))))

noncomputable def avgP (f : (ℕ → ℤ) → ℝ) (xr : ℕ) (m : ℕ) (σ : ℕ → ℤ) : ℝ :=
  (∑ y ∈ Finset.range (2 ^ m), f (Function.update σ xr (σ xr * 2 ^ m + y))) / 2 ^ m

theorem avgP_zero (f : (ℕ → ℤ) → ℝ) (xr : ℕ) (σ : ℕ → ℤ) : avgP f xr 0 σ = f σ := by
  simp [avgP]

theorem avgP_step (f : (ℕ → ℤ) → ℝ) (xr : ℕ) (m : ℕ) (σ : ℕ → ℤ) :
    avgP f xr (m + 1) σ = (avgP f xr m (Function.update σ xr (σ xr * 2 + 1)) +
      avgP f xr m (Function.update σ xr (σ xr * 2 + 0))) / 2 := by
  unfold avgP
  simp only [Function.update_self, Function.update_idem]
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Finset.sum_range_add]
  have e1 : ∀ y : ℕ, (σ xr * 2 + 1) * 2 ^ m + (y : ℤ) = σ xr * 2 ^ (m + 1) + ((2 ^ m + y : ℕ) : ℤ) := by
    intro y; push_cast; ring
  have e0 : ∀ y : ℕ, (σ xr * 2 + 0) * 2 ^ m + (y : ℤ) = σ xr * 2 ^ (m + 1) + (y : ℤ) := by
    intro y; ring
  simp only [e1, e0]
  push_cast
  field_simp
  ring

theorem samp_ht {W : ℕ} (xr cr jr nr : ℕ) (h16 : 16 ≤ xr ∧ 16 ≤ cr ∧ 16 ≤ jr ∧ 16 ≤ nr)
    (hd : xr ≠ cr ∧ xr ≠ jr ∧ xr ≠ nr ∧ cr ≠ jr ∧ cr ≠ nr ∧ jr ≠ nr)
    (B : ℕ) (hBW : B + 2 < W) (P : (ℕ → ℤ) → Prop) (hP : ∀ σ, P σ → σ nr = B)
    (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f) (hfc : ∀ σ z, f (Function.update σ cr z) = f σ)
    (hfj : ∀ σ z, f (Function.update σ jr z) = f σ) :
    PSHT W (SAMPB xr cr jr nr) P
      (fun σ => ∃ σ0, P σ0 ∧ (∀ a, a ≠ xr → a ≠ cr → a ≠ jr → σ a = σ0 a) ∧
        0 ≤ σ xr ∧ σ xr < 2 ^ B)
      f (fun σ => avgP f xr B (Function.update σ xr 0)) B
      (2 + forCost B 1 (2 + 6)) := by
  obtain ⟨hx, hc, hj, hn⟩ := h16
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  have hW1 : 1 ≤ W := by omega
  have hpow : 2 ^ (B + 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hBp : B + 2 < 2 ^ W := lt_of_lt_of_le hBW (Nat.lt_two_pow_self).le
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => ∃ σ0, P σ0 ∧
    (∀ a, a ≠ xr → a ≠ cr → a ≠ jr → σ a = σ0 a) ∧ 0 ≤ σ xr ∧ σ xr < 2 ^ j
  let g : ℕ → (ℕ → ℤ) → ℝ := fun j => avgP f xr (B - j)
  have hfx : ∀ σ σ' : ℕ → ℤ, (∀ a, a ≠ cr → a ≠ jr → σ a = σ' a) → f σ = f σ' := by
    intro σ σ' h
    have : σ' = Function.update (Function.update σ cr (σ' cr)) jr (σ' jr) := by
      funext a
      by_cases a1 : a = jr
      · subst a1; simp
      · by_cases a2 : a = cr
        · subst a2; simp [a1]
        · simp [a1, a2, h a a2 a1]
    rw [this, hfj, hfc]
  have hg : ∀ j, Inv16 (g j) := by
    intro j r r' hA
    simp only [g, avgP]
    rw [hA xr hx]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    apply hf
    intro a ha
    simp only [Function.update_apply]
    split_ifs
    · rfl
    · exact hA a ha
  have hgx : ∀ j σ σ', (∀ a, a ≠ cr → a ≠ jr → σ a = σ' a) → g j σ = g j σ' := by
    intro j σ σ' h
    simp only [g, avgP]
    rw [h xr d1 d2]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    apply hfx
    intro a a1 a2
    simp only [Function.update_apply]
    split_ifs
    · rfl
    · exact h a a1 a2
  have body : ∀ j, j < B → PSHT W (.seq (.coin cr) (.st (.asg xr (.add (.mul (.v xr) (.c 2)) (.v cr)))))
      (fun σ => Inv j σ ∧ σ jr = j) (fun σ => Inv (j + 1) σ ∧ σ jr = j) (g (j + 1)) (g j) 1 (2 + 6) := by
    intro j hjB
    let h : (ℕ → ℤ) → ℝ := fun σ => g (j + 1) (Function.update σ xr (σ xr * 2 + σ cr))
    have hh : Inv16 h := fun r r' hA => by
      simp only [h]
      rw [hA xr hx, hA cr hc]
      exact hg _ _ _ (fun a ha => by
        simp only [Function.update_apply]; split_ifs
        · rfl
        · exact hA a ha)
    have hasg : PSHT W (.st (.asg xr (.add (.mul (.v xr) (.c 2)) (.v cr))))
        (fun σ => ∃ σ1, (Inv j σ1 ∧ σ1 jr = j) ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ1 cr z)
        (fun σ => Inv (j + 1) σ ∧ σ jr = j) (g (j + 1)) h 0 6 := by
      apply PSHT.st _ (hg _) hh
      rintro σ0 ⟨σ1, ⟨⟨σa, ha, hfr, h1, h2⟩, hjj⟩, z, hz, rfl⟩
      apply SHT.asg (by simp [Ex.depth])
      rintro σ rfl
      have ex1 : (Function.update σ1 cr z) xr = σ1 xr := Function.update_of_ne d1 _ _
      have ex2 : (Function.update σ1 cr z) cr = z := Function.update_self _ _ _
      have hpj : (2 : ℤ) ^ j * 2 ≤ 2 ^ B := by
        have : (2 : ℤ) ^ (j + 1) ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
        rwa [pow_succ] at this
      have hBW' : (2 : ℤ) ^ B * 2 < ((2 ^ W : ℕ) : ℤ) := by
        rw [← pow_succ]; exact_mod_cast hpow
      have h2W : (2 : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
        have : (2 : ℤ) ^ 1 ≤ 2 ^ B * 2 := by
          have := one_le_pow₀ (M₀ := ℤ) (a := 2) (n := B) (by norm_num); linarith
        linarith
      have hz' : 0 ≤ z ∧ z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
      refine ⟨hx, ⟨⟨hx, by simp only [Ex.ok]; omega, ?_⟩, hc, ?_⟩, ⟨⟨σa, ha, fun a a1 a2 a3 => ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp only [Ex.eval, ex1]; omega
      · simp only [Ex.eval, ex1, ex2]; omega
      · rw [Function.update_of_ne a1, Function.update_of_ne a2]; exact hfr a a1 a2 a3
      · simp only [Function.update_self, Ex.eval, ex1, ex2]; omega
      · simp only [Function.update_self, Ex.eval, ex1, ex2]; rw [pow_succ]; omega
      · rw [Function.update_of_ne (Ne.symm d2), Function.update_of_ne (Ne.symm d4)]; exact hjj
    have hcoin := PSHT.coin (W := W) cr hc hW1 (fun σ => Inv j σ ∧ σ jr = j) h hh
    refine (PSHT.seq hcoin hasg).mono (fun _ h => h) (fun _ h => h) (hg _) (hg _) (inv16_avg2 hh cr) (hg _)
      (fun _ _ => le_rfl) ?_ (by omega) (by omega)
    rintro σ ⟨_, _⟩
    simp only [h, g, Function.update_self]
    have e : ∀ c : ℤ, avgP f xr (B - (j + 1)) (Function.update (Function.update σ cr c) xr
        ((Function.update σ cr c) xr * 2 + c)) = avgP f xr (B - (j + 1)) (Function.update σ xr (σ xr * 2 + c)) := by
      intro c
      rw [Function.update_of_ne d1]
      exact hgx (j + 1) _ _ (fun a a1 _ => by
        simp only [Function.update_apply]; split_ifs <;> simp_all)
    rw [e 1, e 0, show B - j = (B - (j + 1)) + 1 by omega, avgP_step]
  have hloop := PSHT.forL (W := W) (i := jr) (hi := .v nr) (body := .seq (.coin cr)
      (.st (.asg xr (.add (.mul (.v xr) (.c 2)) (.v cr)))))
    (P := fun σ => Inv 0 σ) B Inv g (Kb := 1) (Tb := 2 + 6)
    hj (by simp [Ex.depth]) hBp
    (fun σ ⟨σ0, h0, hfr, h1, h2⟩ => ⟨σ0, h0, fun a a1 a2 a3 => by
        rw [Function.update_of_ne a3]; exact hfr a a1 a2 a3,
        by rw [Function.update_of_ne d2]; omega, by rw [Function.update_of_ne d2]; omega⟩)
    (fun j σ _ ⟨σ0, h0, hfr, _⟩ => ⟨hn, by
        simp only [Ex.eval]; rw [hfr nr (Ne.symm d3) (Ne.symm d5) (Ne.symm d6)]; exact hP σ0 h0⟩)
    (fun j σ z ⟨σ0, h0, hfr, h1, h2⟩ => ⟨σ0, h0, fun a a1 a2 a3 => by
        rw [Function.update_of_ne a3]; exact hfr a a1 a2 a3,
        by rw [Function.update_of_ne d2]; omega, by rw [Function.update_of_ne d2]; omega⟩)
    hg (fun j σ z => hgx j _ _ (fun a _ a2 => Function.update_of_ne a2 _ _)) body
  have hinit : PSHT W (.st (.asg xr (.c 0))) P (fun σ => Inv 0 σ) (g 0)
      (fun σ => avgP f xr B (Function.update σ xr 0)) 0 2 := by
    apply PSHT.st _ (hg 0) (inv16_upd (hg 0) xr 0)
    intro σ0 hP0
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨hx, by simp [Ex.ok], ⟨σ, hP0, fun a a1 _ _ => Function.update_of_ne a1 _ _,
      by simp [Ex.eval], by simp [Ex.eval]⟩, ?_⟩
    simp [g, Ex.eval]
  refine (PSHT.seq hinit hloop).mono (fun _ h => h) ?_ (hg _) hf (inv16_upd (hg 0) xr 0)
    (inv16_upd (hg 0) xr 0) ?_ (fun _ _ => le_rfl) (by omega) (le_of_eq (by simp [Ex.size]))
  · rintro σ ⟨⟨σ0, h0, hfr, h1, h2⟩, _⟩
    exact ⟨σ0, h0, hfr, h1, h2⟩
  · rintro σ ⟨_, _⟩
    simp only [g, Nat.sub_self, avgP_zero]; exact le_rfl

end KColoringFaster.RAM

namespace KColoringFaster.RAM

theorem avgP_upd0 (f : (ℕ → ℤ) → ℝ) (xr B : ℕ) (σ : ℕ → ℤ) :
    avgP f xr B (Function.update σ xr 0) =
      (∑ y ∈ Finset.range (2 ^ B), f (Function.update σ xr (y : ℤ))) / 2 ^ B := by
  simp [avgP, Function.update_idem]

theorem card_mod_fiber_ge (N M j : ℕ) (hj : j < N) :
    M / N ≤ ((Finset.range M).filter (fun y => y % N = j)).card := by
  have hN : 0 < N := by omega
  calc M / N = (Finset.range (M / N)).card := by simp
    _ = ((Finset.range (M / N)).image (fun t => j + N * t)).card := by
        rw [Finset.card_image_of_injective]
        intro a b h; simp only at h
        exact Nat.eq_of_mul_eq_mul_left hN (by omega)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have : N * (t + 1) ≤ N * (M / N) := Nat.mul_le_mul_left _ ht
          have := Nat.mul_div_le M N
          nlinarith
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem card_mod_fiber_le (N M j : ℕ) (hj : j < N) :
    ((Finset.range M).filter (fun y => y % N = j)).card ≤ M / N + 1 := by
  have hN : 0 < N := by omega
  calc ((Finset.range M).filter (fun y => y % N = j)).card
      ≤ (Finset.range (M / N + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun y => y / N)
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hy
          simp only [Finset.coe_range, Set.mem_Iio]
          have := Nat.div_le_div_right (c := N) hy.1.le
          omega
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
          simp only at hab
          rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, hab, ha.2, hb.2]
    _ = M / N + 1 := by simp

theorem sum_mod_eq (F : ℕ → ℝ) (N M : ℕ) (hN : 0 < N) :
    ∑ y ∈ Finset.range M, F (y % N) =
      ∑ j ∈ Finset.range N, F j * ((Finset.range M).filter (fun y => y % N = j)).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y % N) (t := Finset.range N)
    (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ hN))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]

theorem avg_mod_bounds (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ j ∈ Finset.range N, F j) / (2 * N) ≤ (∑ y ∈ Finset.range M, F (y % N)) / M ∧
      (∑ y ∈ Finset.range M, F (y % N)) / M ≤ 2 * (∑ j ∈ Finset.range N, F j) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq1 : 1 ≤ M / N := (Nat.one_le_div_iff (by omega)).mpr hNM
  have hlo : (M : ℝ) / (2 * N) ≤ ((M / N : ℕ) : ℝ) := by
    have h1 : (M : ℝ) < ((M / N : ℕ) + 1 : ℕ) * N := by
      have e1 := Nat.div_add_mod M N
      have e2 := Nat.mod_lt M (show 0 < N by omega)
      have : M < (M / N + 1) * N := by rw [Nat.add_mul, one_mul, mul_comm]; omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    have : ((M / N : ℕ) : ℝ) ≥ 1 := by exact_mod_cast hq1
    push_cast at h1
    nlinarith
  have hhi : ((M / N : ℕ) : ℝ) + 1 ≤ 2 * M / N := by
    have h1 : ((M / N : ℕ) : ℝ) * N ≤ M := by exact_mod_cast Nat.div_mul_le_self M N
    rw [le_div_iff₀ hN0]
    have : (N : ℝ) ≤ M := by exact_mod_cast hNM
    nlinarith
  rw [sum_mod_eq F N M (by omega)]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hM0, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hc := card_mod_fiber_ge N M j (Finset.mem_range.mp hj)
    have hc' : ((M / N : ℕ) : ℝ) ≤ ((Finset.range M).filter (fun y => y % N = j)).card := by
      exact_mod_cast hc
    have hFj := hF j
    have h2 : (M : ℝ) ≤ ((M / N : ℕ) : ℝ) * (2 * N) := by
      rw [div_le_iff₀ (by positivity)] at hlo; linarith
    calc F j * M ≤ F j * (((M / N : ℕ) : ℝ) * (2 * N)) := mul_le_mul_of_nonneg_left h2 hFj
      _ ≤ F j * ((((Finset.range M).filter (fun y => y % N = j)).card : ℝ) * (2 * N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (by positivity)) hFj
      _ = _ := by ring
  · rw [div_le_div_iff₀ hM0 hN0, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hc := card_mod_fiber_le N M j (Finset.mem_range.mp hj)
    have hc' : (((Finset.range M).filter (fun y => y % N = j)).card : ℝ) ≤ ((M / N : ℕ) : ℝ) + 1 := by
      exact_mod_cast hc
    have hFj := hF j
    have h2 : (((M / N : ℕ) : ℝ) + 1) * N ≤ 2 * M := by
      rw [le_div_iff₀ hN0] at hhi; linarith
    calc F j * (((Finset.range M).filter (fun y => y % N = j)).card : ℝ) * N
        ≤ F j * ((((M / N : ℕ) : ℝ) + 1) * N) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (by positivity)) hFj
      _ ≤ F j * (2 * M) := mul_le_mul_of_nonneg_left h2 hFj
      _ = _ := by ring

end KColoringFaster.RAM
end

section
open Classical

namespace KColoringFaster.RAM
open CongruencyTU

def Fr (X : ℕ → Prop) (σ0 σ : ℕ → ℤ) : Prop := ∀ a, ¬ X a → σ a = σ0 a

theorem Fr.refl (X : ℕ → Prop) (σ : ℕ → ℤ) : Fr X σ σ := fun _ _ => rfl

theorem Fr.trans {X Y : ℕ → Prop} {a b c : ℕ → ℤ} (h1 : Fr X a b) (h2 : Fr Y b c) :
    Fr (fun j => X j ∨ Y j) a c := fun j hj => by
  rw [h2 j (fun h => hj (Or.inr h)), h1 j (fun h => hj (Or.inl h))]

theorem Fr.mono {X Y : ℕ → Prop} {a b : ℕ → ℤ} (h : Fr X a b) (hXY : ∀ j, X j → Y j) : Fr Y a b :=
  fun j hj => h j (fun h' => hj (hXY j h'))

theorem Fr.upd {X : ℕ → Prop} {a b : ℕ → ℤ} (h : Fr X a b) (i : ℕ) (z : ℤ) (hi : X i) :
    Fr X a (Function.update b i z) := fun j hj => by
  rw [Function.update_of_ne (fun e => hj (by rw [e]; exact hi))]; exact h j hj

theorem Fr.symm {X : ℕ → Prop} {a b : ℕ → ℤ} (h : Fr X a b) : Fr X b a := fun j hj => (h j hj).symm

theorem SHT.of_forall'' {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl

def MAPL (i r : ℕ) (hiE bE : Ex) (S : St) : St :=
  St.forL i hiE (.seq S (.wr (.add bE (.v i)) (.v r)))

theorem map_ht {W : ℕ} (i r : ℕ) (hiE bE : Ex) (S : St) (X : ℕ → Prop) (σ0 : ℕ → ℤ)
    (N B : ℕ) (F : ℕ → ℤ) (TS : ℕ)
    (hi16 : 16 ≤ i) (hr16 : 16 ≤ r) (hXi : X i) (hXr : X r)
    (hXB : ∀ a, X a → a < B ∨ B + N ≤ a)
    (hdi : hiE.depth ≤ 14) (hdb : bE.depth ≤ 15)
    (hE : ∀ σ, Fr (fun a => X a ∨ (B ≤ a ∧ a < B + N)) σ0 σ →
      hiE.ok W σ ∧ hiE.eval σ = N ∧ bE.ok W σ ∧ bE.eval σ = B)
    (hN : N + 2 < 2 ^ W) (hB : 16 ≤ B) (hBW : B + N < 2 ^ W)
    (hbody : ∀ j < N, ∀ σ, Fr (fun a => X a ∨ (B ≤ a ∧ a < B + N)) σ0 σ → σ i = j →
      SHT W S (· = σ) (fun σ' => Fr (fun a => X a ∧ a ≠ i) σ σ' ∧ σ' r = F j) TS) :
    SHT W (MAPL i r hiE bE S) (· = σ0)
      (fun σ => Fr (fun a => X a ∨ (B ≤ a ∧ a < B + N)) σ0 σ ∧ ∀ j < N, σ (B + j) = F j)
      (forCost N hiE.size (TS + (bE.size + 4))) := by
  let Y : ℕ → Prop := fun a => X a ∨ (B ≤ a ∧ a < B + N)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => Fr Y σ0 σ ∧ (∀ j' < j, σ (B + j') = F j') ∧ j ≤ N
  have hiB : i < B ∨ B + N ≤ i := hXB i hXi
  have h := SHT.forL (W := W) (i := i) (hi := hiE) (body := .seq S (.wr (.add bE (.v i)) (.v r)))
    (P := (· = σ0)) N Inv (Tb := TS + (bE.size + 4)) hi16 hdi hN
    (fun σ hσ => by
      subst hσ
      exact ⟨fun a ha => by
        rw [Function.update_of_ne (fun e => ha (Or.inl (by rw [e]; exact hXi)))],
        fun j' hj' => absurd hj' (Nat.not_lt_zero _), Nat.zero_le _⟩)
    (fun j σ _ hI => ⟨(hE σ hI.1).1, (hE σ hI.1).2.1⟩)
    (fun j σ z hI => ⟨hI.1.upd i z (Or.inl hXi), fun j' hj' => by
      have := hI.2.2
      rw [Function.update_of_ne (by omega)]; exact hI.2.1 j' hj', hI.2.2⟩)
    (fun j hj => by
      apply SHT.of_forall''
      rintro σ ⟨hI, hσi⟩
      have hS := hbody j hj σ hI.1 hσi
      refine SHT.seq (Q := fun σ => Inv (j + 1) σ ∧ σ i = j) hS ?_
      apply SHT.of_forall''
      rintro σ' ⟨hfr, hr⟩
      have hfr' : Fr Y σ0 σ' := fun a ha => by
        rw [hfr a (fun h => ha (Or.inl h.1)), hI.1 a ha]
      have hi' : σ' i = j := by rw [hfr i (fun h => h.2 rfl), hσi]
      obtain ⟨_, _, hbok, hbev⟩ := hE σ' hfr'
      apply SHT.wr (by simp [Ex.depth]; omega) (by simp [Ex.depth])
      intro σ'' hσ''
      rw [hσ'']
      have hadr : (Ex.eval σ' (.add bE (.v i))).toNat = B + j := by
        simp only [Ex.eval, hbev, hi']; omega
      refine ⟨⟨hbok, by simp [Ex.ok]; omega, ?_⟩, by simp [Ex.ok]; omega, ?_, ?_, ?_⟩
      · simp only [Ex.eval, hbev, hi']; push_cast
        have : ((B : ℤ) + j).natAbs = B + j := by omega
        rw [this]; omega
      · simp only [Ex.eval, hbev, hi']; omega
      · rw [hadr]
        refine ⟨fun a ha => ?_, fun j' hj' => ?_, by omega⟩
        · rw [Function.update_of_ne (fun e => ha (Or.inr ⟨by omega, by omega⟩))]; exact hfr' a ha
        · by_cases hjj : j' = j
          · subst hjj; simp [Ex.eval, hr]
          · rw [Function.update_of_ne (by omega)]
            rw [hfr (B + j') (fun h => by have := hXB _ h.1; omega)]
            exact hI.2.1 j' (by omega)
      · rw [hadr, Function.update_of_ne (by omega)]; exact hi')
  exact h.mono (fun _ h => h) (fun σ ⟨⟨h1, h2, _⟩, _⟩ => ⟨h1, h2⟩) le_rfl

def SUML (i acc r : ℕ) (hiE : Ex) (S : St) : St :=
  .seq (.asg acc (.c 0)) (St.forL i hiE (.seq S (.asg acc (.add (.v acc) (.v r)))))

theorem sum_ht {W : ℕ} (i acc r : ℕ) (hiE : Ex) (S : St) (X : ℕ → Prop) (σ0 : ℕ → ℤ)
    (N : ℕ) (F : ℕ → ℤ) (TS : ℕ)
    (hi16 : 16 ≤ i) (ha16 : 16 ≤ acc) (hr16 : 16 ≤ r) (hXi : X i) (hXa : X acc) (hXr : X r)
    (hia : i ≠ acc) (hra : r ≠ acc) (hdi : hiE.depth ≤ 14)
    (hE : ∀ σ, Fr X σ0 σ → hiE.ok W σ ∧ hiE.eval σ = N)
    (hN : N + 2 < 2 ^ W)
    (hFW : ∀ j < N, (∑ t ∈ Finset.range (j + 1), F t).natAbs < 2 ^ W)
    (hbody : ∀ j < N, ∀ σ, Fr X σ0 σ → σ i = j →
      SHT W S (· = σ) (fun σ' => Fr (fun a => X a ∧ a ≠ i ∧ a ≠ acc) σ σ' ∧ σ' r = F j) TS) :
    SHT W (SUML i acc r hiE S) (· = σ0)
      (fun σ => Fr X σ0 σ ∧ σ acc = ∑ t ∈ Finset.range N, F t)
      (2 + forCost N hiE.size (TS + 4)) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hN
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => Fr X σ0 σ ∧ σ acc = ∑ t ∈ Finset.range j, F t
  have h0 : SHT W (.asg acc (.c 0)) (· = σ0) (fun σ => Fr X σ0 σ ∧ σ acc = 0) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ
    rw [hσ]
    exact ⟨ha16, by simp [Ex.ok],
      (Fr.refl X σ0).upd acc _ hXa, by simp [Ex.eval]⟩
  have h := SHT.forL (W := W) (i := i) (hi := hiE) (body := .seq S (.asg acc (.add (.v acc) (.v r))))
    (P := fun σ => Fr X σ0 σ ∧ σ acc = 0) N Inv (Tb := TS + 4) hi16 hdi hN
    (fun σ hσ => ⟨hσ.1.upd i 0 hXi, by rw [Function.update_of_ne hia.symm, hσ.2]; simp⟩)
    (fun j σ _ hI => hE σ hI.1)
    (fun j σ z hI => ⟨hI.1.upd i z hXi, by rw [Function.update_of_ne hia.symm]; exact hI.2⟩)
    (fun j hj => by
      apply SHT.of_forall''
      rintro σ ⟨hI, hσi⟩
      have hS := hbody j hj σ hI.1 hσi
      refine SHT.seq (Q := fun σ => Inv (j + 1) σ ∧ σ i = j) hS ?_
      apply SHT.of_forall''
      rintro σ' ⟨hfr, hr⟩
      have hfr' : Fr X σ0 σ' := fun a ha => by
        rw [hfr a (fun h => ha h.1), hI.1 a ha]
      have hi' : σ' i = j := by rw [hfr i (fun h => h.2.1 rfl), hσi]
      have hacc : σ' acc = ∑ t ∈ Finset.range j, F t := by
        rw [hfr acc (fun h => h.2.2 rfl), hI.2]
      apply SHT.asg (by simp [Ex.depth])
      intro σ'' hσ''
      rw [hσ'']
      refine ⟨ha16, ⟨by simp [Ex.ok]; omega, by simp [Ex.ok]; omega, ?_⟩, ⟨hfr'.upd acc _ hXa, ?_⟩, ?_⟩
      · simp only [Ex.eval, hacc, hr]; rw [← Finset.sum_range_succ]; exact hFW j hj
      · simp only [Function.update_self, Ex.eval, hacc, hr]; rw [Finset.sum_range_succ]
      · rw [Function.update_of_ne hia]; exact hi')
  have := SHT.seq h0 h
  refine this.mono (fun _ h => h) (fun σ ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩) ?_
  simp

end KColoringFaster.RAM
end

section
open Classical

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

section
variable (I : ListInstance)

noncomputable def zL : ℕ := (encList I).length
noncomputable def zB : ℕ := inBase (zL I)
noncomputable def zS : ℕ := zL I + 2
noncomputable def zA : ℕ := zB I + zL I + 400
noncomputable def zArr (t : ℕ) : ℕ := zA I + t * zS I
noncomputable def zN0 : ℕ := zA I + 16 * zS I + 64

theorem zB_eq : zB I = 16 * zL I + 64 := rfl

theorem zArr_ge (t : ℕ) : 400 ≤ zArr I t := by
  unfold zArr zA; omega

theorem zArr_lt (t : ℕ) (ht : t < 16) : zArr I t + zS I ≤ zN0 I := by
  unfold zArr zN0
  have : t * zS I + zS I ≤ 16 * zS I := by nlinarith
  omega

theorem zArr_disj (t t' : ℕ) (h : t < t') : zArr I t + zS I ≤ zArr I t' := by
  unfold zArr
  have : t * zS I + zS I ≤ t' * zS I := by nlinarith
  omega

theorem zArr_zero : zArr I 0 = zA I := by simp [zArr]

theorem zL_eq : zL I = offN I I.n := encList_length I

theorem nn_le_zL : 1 + I.n * I.n ≤ zL I := by
  rw [zL_eq]; have := offN_mono I 0 I.n (Nat.zero_le _); rw [offN_zero] at this; exact this

theorem eN_le_zL (v : ℕ) (hv : v ≤ I.n) : eN I v + I.n * I.n + v + 1 ≤ zL I := by
  rw [zL_eq]
  have := offN_mono I v I.n hv
  rw [offN_eq] at this
  omega

theorem n_lt_zL : I.n < zL I := by
  have := eN_le_zL I I.n le_rfl; omega

structure GB (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = zL I
  harr : ∀ t, t < 16 → σ (60 + t) = zArr I t
  hx : ∀ j, j < zL I → σ (zArr I 0 + j) = (encList I).getD j 0

def GBa (a : ℕ) : Prop := a = 16 ∨ (60 ≤ a ∧ a < 76) ∨ (zArr I 0 ≤ a ∧ a < zArr I 0 + zL I)

theorem GB.fr {σ0 σ : ℕ → ℤ} (h : GB I σ0) {X : ℕ → Prop} (hf : Fr X σ0 σ)
    (hX : ∀ a, X a → ¬ GBa I a) : GB I σ := by
  refine ⟨?_, fun t ht => ?_, fun j hj => ?_⟩
  · rw [hf 16 (fun h' => hX 16 h' (Or.inl rfl))]; exact h.h16
  · rw [hf (60 + t) (fun h' => hX _ h' (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact h.harr t ht
  · rw [hf _ (fun h' => hX _ h' (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact h.hx j hj

def AH (σ : ℕ → ℤ) (t N : ℕ) (F : ℕ → ℤ) : Prop := ∀ j, j < N → σ (zArr I t + j) = F j

theorem AH.fr {σ0 σ : ℕ → ℤ} {t N : ℕ} {F : ℕ → ℤ} (h : AH I σ0 t N F) {X : ℕ → Prop}
    (hf : Fr X σ0 σ) (hX : ∀ a, X a → a < zArr I t ∨ zArr I t + N ≤ a) : AH I σ t N F := by
  intro j hj
  rw [hf _ (fun h' => by have := hX _ h'; omega)]; exact h j hj

theorem AH.mono {σ : ℕ → ℤ} {t N N' : ℕ} {F : ℕ → ℤ} (h : AH I σ t N F) (hN : N' ≤ N) :
    AH I σ t N' F := fun j hj => h j (by omega)

def Slot (t a : ℕ) : Prop := zArr I t ≤ a ∧ a < zArr I t + zS I

theorem slot_not_GBa (t : ℕ) (ht : 1 ≤ t) (a : ℕ) (h : Slot I t a) : ¬ GBa I a := by
  have := zArr_disj I 0 t (by omega)
  have h4 := zArr_ge I 0
  unfold Slot at h; unfold GBa zS at *; omega

theorem reg_not_GBa (a : ℕ) (h1 : 76 ≤ a) (h2 : a < 400) : ¬ GBa I a := by
  have h4 := zArr_ge I 0
  unfold GBa; omega

end

def ABASE (t : ℕ) : St := .asg (60 + t) (.add (.v 60) (.mul (.c t) (.add (.v 16) (.c 2))))

def ABS : ℕ → St
  | 0 => .skip
  | t + 1 => .seq (ABS t) (ABASE (t + 1))

def INIT0 : St := .seq (.asg 60 (.add (.v 18) (.c 400))) (ABS 15)

def COPY0 : St := MAPL 21 22 (.v 16) (.v 60) (.asg 22 (.rd (.add (.v 17) (.v 21))))

section
variable (I : ListInstance)

def WOK (W : ℕ) : Prop := 4 * zN0 I + 1000 < 2 ^ W

theorem abs_ht (W : ℕ) (hW : WOK I W) (s45 : ℤ) (t : ℕ) (ht : t ≤ 15) :
    SHT W (ABS t) (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ σ 60 = zArr I 0)
      (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ ∀ t', t' ≤ t → σ (60 + t') = zArr I t') (8 * t) := by
  induction t with
  | zero =>
    exact (SHT.skip _).mono (fun _ h => h) (fun σ ⟨h1, h2⟩ => ⟨h1, fun t' ht' => by
      obtain rfl : t' = 0 := by omega
      simpa using h2⟩) le_rfl
  | succ t ih =>
    refine (SHT.seq (T2 := 8) (ih (by omega)) ?_).mono (fun _ h => h) (fun _ h => h) (by omega)
    apply SHT.asg (by simp [ABASE, Ex.depth])
    rintro σ ⟨⟨⟨h16, h17, h18, hin, hz⟩, h45⟩, ha⟩
    have hL := n_lt_zL I
    have hs : zArr I (t + 1) < 2 ^ W := by
      have := zArr_lt I (t + 1) (by omega); unfold WOK at hW; omega
    have h60 := ha 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at h60
    have e1 : Ex.eval σ ((Ex.v 60).add ((Ex.c ↑(t + 1)).mul ((Ex.v 16).add (Ex.c 2)))) = zArr I (t + 1) := by
      simp only [Ex.eval, h60, h16]
      unfold zArr zS zL; push_cast; ring
    refine ⟨by omega, ?_, ⟨⟨?_, ?_, ?_, fun j hj => ?_, fun a ha' => ?_⟩, by rw [Function.update_of_ne (by omega)]; exact h45⟩, fun t' ht' => ?_⟩
    · have hp : ((t:ℤ) + 1) * ((zL I : ℤ) + 2) = (zArr I (t+1) : ℤ) - (zArr I 0 : ℤ) := by
        unfold zArr zS; push_cast; ring
      have h0 := zArr_ge I 0
      have hl : zArr I 0 ≤ zArr I (t + 1) := by unfold zArr; omega
      have hzl : zL I + 2 < 2 ^ W := by
        have : zS I ≤ zArr I (t + 1) := by unfold zArr; nlinarith
        unfold zS at this; omega
      change σ 16 = (zL I : ℤ) at h16
      simp only [Ex.ok, Ex.eval, h60, h16]
      push_cast
      rw [hp]
      refine ⟨by norm_num, ⟨by omega, ⟨by norm_num, by omega, by omega⟩, by omega⟩, by omega⟩
    · rw [Function.update_of_ne (by omega)]; exact h16
    · rw [Function.update_of_ne (by omega)]; exact h17
    · rw [Function.update_of_ne (by omega)]; exact h18
    · rw [Function.update_of_ne (by unfold inBase; omega)]; exact hin j hj
    · have : 80 ≤ inBase (encList I).length := by
        unfold inBase; have := n_lt_zL I; unfold zL at this; omega
      rw [Function.update_of_ne (by omega)]; exact hz a ha'
    · rcases Nat.lt_or_ge t' (t + 1) with h | h
      · rw [Function.update_of_ne (by omega)]; exact ha t' (by omega)
      · obtain rfl : t' = t + 1 := by omega
        rw [Function.update_self, e1]

def CSETUP (L : ℕ) : ℕ := 4 + 120 + forCost L 1 (5 + (1 + 4))

theorem setup_ht (W : ℕ) (hW : WOK I W) (s45 : ℤ) :
    SHT W (.seq INIT0 COPY0) (fun σ => PreS (encList I) σ ∧ σ 45 = s45)
      (fun σ => GB I σ ∧ σ 45 = s45) (CSETUP (zL I)) := by
  have hL := n_lt_zL I
  have h0 := zArr_ge I 0
  have hA0 : zArr I 0 = zB I + zL I + 400 := by rw [zArr_zero]; rfl
  have hlt := zArr_lt I 0 (by norm_num)
  unfold WOK at hW
  have hzB := zB_eq I
  have hiB : inBase (encList I).length = zB I := rfl
  have hlen : (encList I).length = zL I := rfl
  have s1 : SHT W (.asg 60 (.add (.v 18) (.c 400))) (fun σ => PreS (encList I) σ ∧ σ 45 = s45)
      (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ σ 60 = zArr I 0) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨h16, h17, h18, hin, hz⟩, h45⟩
    change σ 18 = (zB I : ℤ) + (zL I : ℤ) at h18
    change σ 17 = (zB I : ℤ) at h17
    change σ 16 = (zL I : ℤ) at h16
    change ∀ j < zL I, σ (zB I + j) = (encList I).getD j 0 at hin
    change ∀ a, zB I + zL I ≤ a → σ a = 0 at hz
    simp only [Ex.ok, Ex.eval, h18]
    refine ⟨by norm_num, ⟨by norm_num, by simp; omega, by omega⟩, ⟨⟨?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h45⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h16
    · rw [Function.update_of_ne (by norm_num)]; exact h17
    · rw [Function.update_of_ne (by norm_num)]; exact h18
    · rw [Function.update_of_ne (by omega)]; exact hin j hj
    · rw [Function.update_of_ne (by omega)]; exact hz a ha
    · rw [Function.update_self, hA0]; push_cast; ring
  have s2 := abs_ht I W hW s45 15 le_rfl
  have hc : SHT W COPY0 (fun σ => (PreS (encList I) σ ∧ σ 45 = s45) ∧ ∀ t', t' ≤ 15 → σ (60 + t') = zArr I t')
      (fun σ => GB I σ ∧ σ 45 = s45) (forCost (zL I) 1 (5 + (1 + 4))) := by
    apply SHT.of_forall''
    rintro σ0 ⟨⟨⟨h16, h17, h18, hin, hz⟩, h45⟩, ha⟩
    change σ0 16 = (zL I : ℤ) at h16
    change σ0 17 = (zB I : ℤ) at h17
    change ∀ j < zL I, σ0 (zB I + j) = (encList I).getD j 0 at hin
    have h60 := ha 0 (by norm_num)
    simp only [Nat.add_zero] at h60
    have hm := map_ht (W := W) 21 22 (.v 16) (.v 60) (.asg 22 (.rd (.add (.v 17) (.v 21))))
      (fun a => a = 21 ∨ a = 22) σ0 (zL I) (zArr I 0) (fun j => (encList I).getD j 0) 5
      (by norm_num) (by norm_num) (Or.inl rfl) (Or.inr rfl) (fun a ha => by omega)
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 16 (by omega), h16],
        by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 60 (by omega), h60]⟩)
      (by omega) (by omega) (by omega)
      (fun j hj σ hf hσ => by
        apply SHT.asg (by simp [Ex.depth])
        intro σ' hσ'
        rw [hσ']
        have e17 : σ 17 = zB I := by rw [hf 17 (by omega), h17]
        have ev : (Ex.eval σ ((Ex.v 17).add (Ex.v 21))).toNat = zB I + j := by
          simp only [Ex.eval, e17, hσ]; omega
        refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_, ?_⟩
        · simp only [Ex.eval, e17, hσ]; omega
        · rw [ev] at *; simp only [Ex.eval, e17, hσ]; push_cast; omega
        · intro a ha
          rw [Function.update_of_ne (fun e => ha ⟨Or.inr e, by omega⟩)]
        · simp only [Function.update_self, Ex.eval, e17, hσ]
          rw [show ((zB I : ℤ) + j).toNat = zB I + j by omega, hf _ (by omega), hin j hj])
    refine hm.mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hf, hv⟩
    refine ⟨⟨by rw [hf 16 (by omega), h16], fun t ht => ?_, fun j hj => hv j hj⟩, by rw [hf 45 (by omega), h45]⟩
    rw [hf (60 + t) (by omega), ha t (by omega)]
  refine (SHT.seq (SHT.seq s1 s2) hc).mono (fun _ h => h) (fun _ h => h) ?_
  unfold CSETUP; simp [Ex.size]

theorem AH.upd_out {σ : ℕ → ℤ} {t N : ℕ} {F : ℕ → ℤ} (h : AH I σ t N F) (a : ℕ) (z : ℤ)
    (ha : a < zArr I t ∨ zArr I t + N ≤ a) : AH I (Function.update σ a z) t N F := by
  intro j hj; rw [Function.update_of_ne (by omega)]; exact h j hj

theorem AH.snoc {σ : ℕ → ℤ} {t N : ℕ} {F : ℕ → ℤ} (h : AH I σ t N F) (hN : σ (zArr I t + N) = F N) :
    AH I σ t (N + 1) F := by
  intro j hj
  rcases Nat.lt_or_ge j N with h' | h'
  · exact h j h'
  · obtain rfl : j = N := by omega
    exact hN

end

def PK : St := .seq (.wr (.add (.v 61) (.v 101)) (.rd (.add (.v 60) (.v 100))))
  (.seq (.wr (.add (.v 62) (.v 101)) (.v 102))
  (.seq (.asg 100 (.add (.v 100) (.c 1))) (.asg 101 (.add (.v 101) (.c 1)))))

def PV : St := .seq (.seq (.asg 103 (.rd (.add (.v 60) (.v 100))))
  (.seq (.wr (.add (.v 63) (.v 102)) (.v 103)) (.asg 100 (.add (.v 100) (.c 1)))))
  (St.forL 104 (.v 103) PK)

def PARSE : St := .seq (.seq (.asg 40 (.rd (.v 60)))
  (.seq (.asg 100 (.add (.c 1) (.mul (.v 40) (.v 40)))) (.asg 101 (.c 0))))
  (.seq (St.forL 102 (.v 40) PV) (.asg 41 (.v 101)))

section
variable (I : ListInstance) (σ0 : ℕ → ℤ)

def XP (a : ℕ) : Prop := a = 40 ∨ a = 41 ∨ (100 ≤ a ∧ a ≤ 104) ∨ Slot I 1 a ∨ Slot I 2 a ∨ Slot I 3 a

noncomputable def valZ (e : ℕ) : ℤ := (val I e : ℤ)
noncomputable def ownZ (e : ℕ) : ℤ := (own I e : ℤ)
noncomputable def szZ (v : ℕ) : ℤ := (szN I v : ℤ)

def PI (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (XP I) σ0 σ ∧ σ 40 = I.n ∧ σ 100 = offN I v ∧ σ 101 = eN I v ∧
    AH I σ 1 (eN I v) (valZ I) ∧ AH I σ 2 (eN I v) (ownZ I) ∧ AH I σ 3 v (szZ I)

def PI2 (v t : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (XP I) σ0 σ ∧ σ 40 = I.n ∧ σ 102 = v ∧ σ 103 = szN I v ∧ σ 100 = offN I v + 1 + t ∧
    σ 101 = eN I v + t ∧
    AH I σ 1 (eN I v + t) (valZ I) ∧ AH I σ 2 (eN I v + t) (ownZ I) ∧ AH I σ 3 (v + 1) (szZ I)

theorem slot_facts : ∀ t, t < 16 → 400 ≤ zArr I t ∧ zArr I t + zS I ≤ zN0 I :=
  fun t ht => ⟨zArr_ge I t, zArr_lt I t ht⟩

theorem PI2_next (W : ℕ) (hW : WOK I W) (v t : ℕ) (hv : v < I.n) (ht : t < szN I v)
    (σ σ' : ℕ → ℤ) (h : PI2 I σ0 v t σ)
    (hfr : ∀ a, a ≠ zArr I 1 + (eN I v + t) → a ≠ zArr I 2 + (eN I v + t) → a ≠ 100 → a ≠ 101 →
      σ' a = σ a)
    (e1 : σ' (zArr I 1 + (eN I v + t)) = colN I v t) (e2 : σ' (zArr I 2 + (eN I v + t)) = v)
    (e3 : σ' 100 = σ 100 + 1) (e4 : σ' 101 = σ 101 + 1) : PI2 I σ0 v (t + 1) σ' := by
  obtain ⟨hf, h40, h102, h103, h100, h101, hA1, hA2, hA3⟩ := h
  have hS := zArr_disj I 0 1 (by norm_num)
  have hS2 := zArr_disj I 1 2 (by norm_num)
  have hS3 := zArr_disj I 2 3 (by norm_num)
  have hl3 := zArr_lt I 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have heN := eN_le_zL I (v + 1) hv
  rw [eN_succ] at heN
  obtain ⟨hval, hown⟩ := ents_at I v t hv ht
  refine ⟨fun a ha => ?_, ?_, ?_, h103 ▸ ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · unfold XP Slot at ha
    rw [hfr a (by omega) (by omega) (by omega) (by omega)]; exact hf a (by unfold XP Slot; omega)
  · rw [hfr 40 (by omega) (by omega) (by omega) (by omega)]; exact h40
  · rw [hfr 102 (by omega) (by omega) (by omega) (by omega)]; exact h102
  · rw [hfr 103 (by omega) (by omega) (by omega) (by omega)]
  · rw [e3, h100]; push_cast; ring
  · rw [e4, h101]; push_cast; ring
  · rcases Nat.lt_or_ge j (eN I v + t) with hj' | hj'
    · rw [hfr _ (by omega) (by omega) (by omega) (by omega)]; exact hA1 j hj'
    · obtain rfl : j = eN I v + t := by omega
      rw [e1, valZ, hval]
  · rcases Nat.lt_or_ge j (eN I v + t) with hj' | hj'
    · rw [hfr _ (by omega) (by omega) (by omega) (by omega)]; exact hA2 j hj'
    · obtain rfl : j = eN I v + t := by omega
      rw [e2, ownZ, hown]
  · rw [hfr _ (by omega) (by omega) (by omega) (by omega)]; exact hA3 j hj

theorem pk_ht (W : ℕ) (hW : WOK I W) (hG : GB I σ0) (v t : ℕ) (hv : v < I.n) (ht : t < szN I v) :
    SHT W PK (fun σ => PI2 I σ0 v t σ ∧ σ 104 = t) (fun σ => PI2 I σ0 v (t + 1) σ ∧ σ 104 = t) 21 := by
  unfold WOK at hW
  have hS := zArr_disj I 0 1 (by norm_num)
  have hS2 := zArr_disj I 1 2 (by norm_num)
  have hS3 := zArr_disj I 2 3 (by norm_num)
  have hl3 := zArr_lt I 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have heN := eN_le_zL I (v + 1) hv
  rw [eN_succ] at heN
  have hoff : offN I v + 1 + t < zL I := by rw [offN_eq]; omega
  obtain ⟨hval, hown⟩ := ents_at I v t hv ht
  have hcol := encList_col I v t hv ht
  apply SHT.of_wp (by decide) _ (by decide)
  rintro σ ⟨⟨hfr, h40, h102, h103, h100, h101, hA1, hA2, hA3⟩, h104⟩
  have h60 : σ 60 = zArr I 0 := by
    rw [hfr 60 (by unfold XP Slot; omega)]; have := hG.harr 0 (by norm_num); simpa using this
  have h61 : σ 61 = zArr I 1 := by rw [hfr 61 (by unfold XP Slot; omega)]; exact hG.harr 1 (by norm_num)
  have h62 : σ 62 = zArr I 2 := by rw [hfr 62 (by unfold XP Slot; omega)]; exact hG.harr 2 (by norm_num)
  have hx : σ (zArr I 0 + (offN I v + 1 + t)) = colN I v t := by
    rw [hfr _ (by unfold XP Slot; omega), hG.hx _ hoff, hcol]
  have a1 : ((zArr I 1 : ℤ) + ((eN I v : ℤ) + t)).toNat = zArr I 1 + (eN I v + t) := by omega
  have a2 : ((zArr I 2 : ℤ) + ((eN I v : ℤ) + t)).toNat = zArr I 2 + (eN I v + t) := by omega
  have a0 : ((zArr I 0 : ℤ) + ((offN I v : ℤ) + 1 + t)).toNat = zArr I 0 + (offN I v + 1 + t) := by omega
  simp only [PK, wp, Ex.ok, Ex.eval, h60, h61, h100, h101, a0, a1, hx]
  simp (disch := omega) only [Function.update_of_ne, Function.update_self, h62, h100, h101, a2, h102]
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  constructorm* _ ∧ _
  all_goals (try norm_num)
  all_goals (try omega)
  all_goals (try exact hW0)
  apply PI2_next I σ0 W hW v t hv ht σ _ ⟨hfr, h40, h102, h103, h100, h101, hA1, hA2, hA3⟩
  · intro a b1 b2 b3 b4
    rw [Function.update_of_ne b4, Function.update_of_ne b3, Function.update_of_ne b2, Function.update_of_ne b1]
  all_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self, h100, h101]

theorem PI2.upd104 {v t : ℕ} {σ : ℕ → ℤ} (h : PI2 I σ0 v t σ) (z : ℤ) :
    PI2 I σ0 v t (Function.update σ 104 z) := by
  obtain ⟨hf, h40, h102, h103, h100, h101, hA1, hA2, hA3⟩ := h
  have h0 := zArr_ge I 1; have h2 := zArr_ge I 2; have h3 := zArr_ge I 3
  refine ⟨hf.upd 104 z (by unfold XP; omega), ?_, ?_, ?_, ?_, ?_, hA1.upd_out I _ _ (by omega),
    hA2.upd_out I _ _ (by omega), hA3.upd_out I _ _ (by omega)⟩
  all_goals (rw [Function.update_of_ne (by omega)]; assumption)

theorem PI2_start (W : ℕ) (hW : WOK I W) (v : ℕ) (hv : v < I.n)
    (σ σ' : ℕ → ℤ) (h : PI I σ0 v σ) (h102 : σ 102 = v)
    (hfr : ∀ a, a ≠ zArr I 3 + v → a ≠ 103 → a ≠ 100 → σ' a = σ a)
    (e1 : σ' 103 = szN I v) (e2 : σ' (zArr I 3 + v) = szN I v)
    (e3 : σ' 100 = σ 100 + 1) : PI2 I σ0 v 0 σ' := by
  obtain ⟨hf, h40, h100, h101, hA1, hA2, hA3⟩ := h
  have hS := zArr_disj I 0 1 (by norm_num)
  have hS2 := zArr_disj I 1 2 (by norm_num)
  have hS3 := zArr_disj I 2 3 (by norm_num)
  have hl3 := zArr_lt I 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have heN := eN_le_zL I (v + 1) hv
  rw [eN_succ] at heN
  refine ⟨fun a ha => ?_, ?_, ?_, e1, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · unfold XP Slot at ha
    rw [hfr a (by omega) (by omega) (by omega)]; exact hf a (by unfold XP Slot; omega)
  · rw [hfr 40 (by omega) (by omega) (by omega)]; exact h40
  · rw [hfr 102 (by omega) (by omega) (by omega)]; exact h102
  · rw [e3, h100]; push_cast; ring
  · rw [hfr 101 (by omega) (by omega) (by omega), h101]; simp
  · rw [hfr _ (by omega) (by omega) (by omega)]; exact hA1 j (by omega)
  · rw [hfr _ (by omega) (by omega) (by omega)]; exact hA2 j (by omega)
  · rcases Nat.lt_or_ge j v with hj' | hj'
    · rw [hfr _ (by omega) (by omega) (by omega)]; exact hA3 j hj'
    · obtain rfl : j = v := by omega
      rw [e2, szZ]

theorem PI_of_PI2 (v : ℕ) (σ : ℕ → ℤ) (h : PI2 I σ0 v (szN I v) σ) : PI I σ0 (v + 1) σ := by
  obtain ⟨hf, h40, h102, h103, h100, h101, hA1, hA2, hA3⟩ := h
  refine ⟨hf, h40, ?_, ?_, ?_, ?_, hA3⟩
  · rw [h100, offN_succ]; push_cast; ring
  · rw [h101, eN_succ]; push_cast; ring
  · rw [eN_succ]; exact hA1
  · rw [eN_succ]; exact hA2

theorem PI.upd102 {v : ℕ} {σ : ℕ → ℤ} (h : PI I σ0 v σ) (z : ℤ) :
    PI I σ0 v (Function.update σ 102 z) := by
  obtain ⟨hf, h40, h100, h101, hA1, hA2, hA3⟩ := h
  have h0 := zArr_ge I 1; have h2 := zArr_ge I 2; have h3 := zArr_ge I 3
  refine ⟨hf.upd 102 z (by unfold XP; omega), ?_, ?_, ?_, hA1.upd_out I _ _ (by omega),
    hA2.upd_out I _ _ (by omega), hA3.upd_out I _ _ (by omega)⟩
  all_goals (rw [Function.update_of_ne (by omega)]; assumption)

def CPK : ℕ := 21
def CPV (s : ℕ) : ℕ := 5 + 5 + 4 + forCost s 1 CPK

theorem pv_ht (W : ℕ) (hW : WOK I W) (hG : GB I σ0) (v : ℕ) (hv : v < I.n) :
    SHT W PV (fun σ => PI I σ0 v σ ∧ σ 102 = v) (fun σ => PI I σ0 (v + 1) σ ∧ σ 102 = v)
      (CPV (szN I v)) := by
  have hW' := hW
  unfold WOK at hW
  have hS := zArr_disj I 0 1 (by norm_num)
  have hS2 := zArr_disj I 1 2 (by norm_num)
  have hS3 := zArr_disj I 2 3 (by norm_num)
  have hl3 := zArr_lt I 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have heN := eN_le_zL I (v + 1) hv
  rw [eN_succ] at heN
  have hoff : offN I v < zL I := by rw [offN_eq]; omega
  have hsz := encList_size I v hv
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have s1 : SHT W (.seq (.asg 103 (.rd (.add (.v 60) (.v 100))))
      (.seq (.wr (.add (.v 63) (.v 102)) (.v 103)) (.asg 100 (.add (.v 100) (.c 1)))))
      (fun σ => PI I σ0 v σ ∧ σ 102 = v) (fun σ => PI2 I σ0 v 0 σ) 14 := by
    apply SHT.of_wp (by decide) _ (by decide)
    rintro σ ⟨⟨hfr, h40, h100, h101, hA1, hA2, hA3⟩, h102⟩
    have h60 : σ 60 = zArr I 0 := by
      rw [hfr 60 (by unfold XP Slot; omega)]; have := hG.harr 0 (by norm_num); simpa using this
    have h63 : σ 63 = zArr I 3 := by rw [hfr 63 (by unfold XP Slot; omega)]; exact hG.harr 3 (by norm_num)
    have hx : σ (zArr I 0 + offN I v) = szN I v := by
      rw [hfr _ (by unfold XP Slot; omega), hG.hx _ hoff, hsz]
    have a0 : ((zArr I 0 : ℤ) + (offN I v : ℤ)).toNat = zArr I 0 + offN I v := by omega
    have a3 : ((zArr I 3 : ℤ) + (v : ℤ)).toNat = zArr I 3 + v := by omega
    simp only [wp, Ex.ok, Ex.eval, h60, h100, a0, hx]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, h63, h102, a3, h100]
    constructorm* _ ∧ _
    all_goals (try norm_num)
    all_goals (try omega)
    all_goals (try exact hW0)
    apply PI2_start I σ0 W hW' v hv σ _ ⟨hfr, h40, h100, h101, hA1, hA2, hA3⟩ h102
    · intro a b1 b2 b3
      rw [Function.update_of_ne b3, Function.update_of_ne b1, Function.update_of_ne b2]
    all_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self, h100]
  have s2 := SHT.forL (W := W) (i := 104) (hi := .v 103) (body := PK) (P := PI2 I σ0 v 0) (szN I v)
    (PI2 I σ0 v) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => h.upd104 I σ0 _)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.2.2.2.1⟩)
    (fun j σ z h => h.upd104 I σ0 _)
    (fun t ht => pk_ht I σ0 W hW' hG v t hv ht)
  refine (SHT.seq s1 s2).mono (T' := CPV (szN I v)) (fun _ h => h) ?_ (by simp [CPV, CPK, Ex.size])
  rintro σ ⟨h, h104⟩
  refine ⟨PI_of_PI2 I σ0 v σ h, h.2.2.1⟩

def PD (σ : ℕ → ℤ) : Prop :=
  Fr (XP I) σ0 σ ∧ σ 40 = I.n ∧ σ 41 = NE I ∧
    AH I σ 1 (NE I) (valZ I) ∧ AH I σ 2 (NE I) (ownZ I) ∧ AH I σ 3 I.n (szZ I)

def CPARSE (n L : ℕ) : ℕ := 15 + forCost n 1 (CPV L) + 2

theorem cpv_mono {s s' : ℕ} (h : s ≤ s') : CPV s ≤ CPV s' := by
  unfold CPV forCost; have := Nat.mul_le_mul_right (CPK + 4 + (1 + (1 + 2)) + 2) h; omega

theorem szN_le_zL (v : ℕ) (hv : v < I.n) : szN I v ≤ zL I := by
  have := eN_le_zL I (v + 1) hv; rw [eN_succ] at this; omega

theorem parse_ht (W : ℕ) (hW : WOK I W) (hG : GB I σ0) :
    SHT W PARSE (· = σ0) (PD I σ0) (CPARSE I.n (zL I)) := by
  have hW' := hW
  unfold WOK at hW
  have hS := zArr_disj I 0 1 (by norm_num)
  have hS2 := zArr_disj I 1 2 (by norm_num)
  have hS3 := zArr_disj I 2 3 (by norm_num)
  have hl3 := zArr_lt I 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hzs : zS I = zL I + 2 := rfl
  have hnn := nn_le_zL I
  have hnL := n_lt_zL I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hx0 : σ0 (zArr I 0) = I.n := by
    have := hG.hx 0 (by have := n_lt_zL I; omega); rw [Nat.add_zero, encList_getD_zero] at this; exact this
  have s1 : SHT W (.seq (.asg 40 (.rd (.v 60)))
      (.seq (.asg 100 (.add (.c 1) (.mul (.v 40) (.v 40)))) (.asg 101 (.c 0))))
      (· = σ0) (PI I σ0 0) 11 := by
    apply SHT.of_wp (by decide) _ (by decide)
    intro σ hσ
    rw [hσ]
    have h60 : σ0 60 = zArr I 0 := by have := hG.harr 0 (by norm_num); simpa using this
    have a0 : ((zArr I 0 : ℤ)).toNat = zArr I 0 := by omega
    simp only [wp, Ex.ok, Ex.eval, h60, a0, hx0]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    have hnn' : ((I.n : ℤ) * I.n).natAbs = I.n * I.n := by
      rw [show ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    constructorm* _ ∧ _
    all_goals (try norm_num)
    all_goals (try omega)
    all_goals (try exact hW0)
    · refine ⟨fun a ha => ?_, ?_, ?_, ?_, fun j hj => absurd hj (by simp [eN]),
        fun j hj => absurd hj (by simp [eN]), fun j hj => absurd hj (by omega)⟩
      · unfold XP at ha
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
        rw [offN_zero]; push_cast; ring
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self]; simp [eN]
    all_goals omega
  have s2 := SHT.forL (W := W) (i := 102) (hi := .v 40) (body := PV) (P := PI I σ0 0) I.n
    (PI I σ0) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => h.upd102 I σ0 _)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval]; exact h.2.1⟩)
    (fun j σ z h => h.upd102 I σ0 _)
    (fun v hv => (pv_ht I σ0 W hW' hG v hv).cost_le (cpv_mono (szN_le_zL I v hv)))
  have s3 : SHT W (.asg 41 (.v 101)) (fun σ => PI I σ0 I.n σ ∧ σ 102 = I.n) (PD I σ0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hf, h40, h100, h101, hA1, hA2, hA3⟩, _⟩
    refine ⟨by norm_num, by simp [Ex.ok], ⟨hf.upd 41 _ (by unfold XP; omega), ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [Function.update_of_ne (by omega)]; exact h40
    · rw [Function.update_self]; simp [Ex.eval, h101, NE_eq]
    · rw [NE_eq]; exact hA1.upd_out I _ _ (by omega)
    · rw [NE_eq]; exact hA2.upd_out I _ _ (by omega)
    · exact hA3.upd_out I _ _ (by omega)
  refine (SHT.seq s1 (SHT.seq s2 s3)).mono (fun _ h => h) (fun _ h => h) ?_
  simp [CPARSE, Ex.size]; omega

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical

namespace KColoringFaster.RAM
open CongruencyTU

theorem forCost_monoN {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

def IEQ (r : ℕ) (a b : Ex) : St := St.ifEq a b (.asg r (.c 1)) (.asg r (.c 0))
def ILE (r : ℕ) (a b : Ex) : St := .ite a b (.asg r (.c 1)) (.asg r (.c 0))

def cIEQ (a b : Ex) : ℕ := a.size + b.size + ((b.size + a.size + 6) + 4)
def cILE (a b : Ex) : ℕ := a.size + b.size + 6

theorem ieq_ht {W : ℕ} (r : ℕ) (a b : Ex) (hr : 16 ≤ r) (hda : a.depth ≤ 15) (hdb : b.depth ≤ 15)
    (σ : ℕ → ℤ) (hok : a.ok W σ ∧ b.ok W σ) (hW : W ≠ 0) :
    SHT W (IEQ r a b) (· = σ)
      (· = Function.update σ r (if a.eval σ = b.eval σ then 1 else 0)) (cIEQ a b) := by
  have h1 : (1 : ℤ).natAbs < 2 ^ W := by simpa using hW
  have := SHT.ifEq (W := W) (s1 := .asg r (.c 1)) (s2 := .asg r (.c 0)) (P := (· = σ))
    (Q := (· = Function.update σ r (if a.eval σ = b.eval σ then 1 else 0))) (T1 := 2) (T2 := 2)
    hda hdb (fun σ' h => by rw [h]; exact hok)
    (by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨rfl, he⟩
      exact ⟨hr, by simp [Ex.ok, hW], by simp [Ex.eval, he]⟩)
    (by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨rfl, he⟩
      exact ⟨hr, by simp [Ex.ok], by simp [Ex.eval, he]⟩)
  exact this.mono (fun _ h => h) (fun _ h => h) (by unfold cIEQ; omega)

theorem ile_ht {W : ℕ} (r : ℕ) (a b : Ex) (hr : 16 ≤ r) (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (σ : ℕ → ℤ) (hok : a.ok W σ ∧ b.ok W σ) (hW : W ≠ 0) :
    SHT W (ILE r a b) (· = σ)
      (· = Function.update σ r (if a.eval σ ≤ b.eval σ then 1 else 0)) (cILE a b) := by
  have h1 : (1 : ℤ).natAbs < 2 ^ W := by simpa using hW
  have := SHT.ite (W := W) (s1 := .asg r (.c 1)) (s2 := .asg r (.c 0)) (P := (· = σ))
    (Q := (· = Function.update σ r (if a.eval σ ≤ b.eval σ then 1 else 0))) (T1 := 2) (T2 := 2)
    hda hdb (fun σ' h => by rw [h]; exact hok)
    (by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨rfl, he⟩
      exact ⟨hr, by simp [Ex.ok, hW], by simp [Ex.eval, he]⟩)
    (by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨rfl, he⟩
      exact ⟨hr, by simp [Ex.ok], by simp [Ex.eval, he]⟩)
  exact this.mono (fun _ h => h) (fun _ h => h) (by unfold cILE; omega)

theorem asg_mul01 {W : ℕ} (i : ℕ) (A : Ex) (r : ℕ) (σ : ℕ → ℤ) (hi : 16 ≤ i) (hr : 16 ≤ r)
    (hdA : A.depth ≤ 14) (hA : A.ok W σ ∧ 16 ≤ A.eval σ)
    (hx : σ (A.eval σ).toNat = 0 ∨ σ (A.eval σ).toNat = 1) (hy : σ r = 0 ∨ σ r = 1) (hW : 2 ≤ W) :
    SHT W (.asg i (.mul (.rd A) (.sub (.c 1) (.v r)))) (· = σ)
      (· = Function.update σ i (σ (A.eval σ).toNat * (1 - σ r))) (A.size + 6) := by
  have h4 : (4 : ℕ) ≤ 2 ^ W := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  apply SHT.asg (by simp [Ex.depth]; omega)
  intro σ' hσ'
  rw [hσ']
  refine ⟨hi, ⟨⟨hA.1, hA.2⟩, ⟨by simp [Ex.ok]; omega, hr, ?_⟩, ?_⟩, rfl⟩
  · simp only [Ex.eval]; rcases hy with h | h <;> rw [h] <;> simp <;> omega
  · simp only [Ex.eval]
    rcases hy with h | h <;> rcases hx with h' | h' <;> rw [h, h'] <;> simp <;> omega

end KColoringFaster.RAM

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def EVe (ir : ℕ) : Ex := .rd (.add (.v 61) (.v ir))

def FFI : St := IEQ 114 (EVe 112) (EVe 110)
def FFS : St := .seq (SUML 112 113 114 (.v 110) FFI) (IEQ 111 (.v 113) (.c 0))
def FFP : St := MAPL 110 111 (.v 41) (.v 64) FFS

def RKI : St := .seq (ILE 119 (EVe 115) (EVe 116))
  (.asg 118 (.mul (.rd (.add (.v 64) (.v 116))) (.sub (.c 1) (.v 119))))
def RKS : St := SUML 116 117 118 (.v 41) RKI
def RKP : St := MAPL 115 117 (.v 41) (.v 65) RKS

def DCI : St := .asg 121 (.rd (.add (.v 64) (.v 120)))
def DCP : St := SUML 120 42 121 (.v 41) DCI

def RENAME : St := .seq FFP (.seq RKP DCP)

section
variable (I : ListInstance)

structure RP (σ : ℕ → ℤ) : Prop where
  hG : GB I σ
  h40 : σ 40 = I.n
  h41 : σ 41 = NE I
  hEV : AH I σ 1 (NE I) (valZ I)
  hEO : AH I σ 2 (NE I) (ownZ I)
  hSZ : AH I σ 3 I.n (szZ I)

noncomputable def ffZ (e : ℕ) : ℤ := if IsFirst I e then 1 else 0
noncomputable def rkZ (e : ℕ) : ℤ := (rk I (val I e) : ℤ)

theorem NE_le_zL : NE I + I.n * I.n + I.n + 1 ≤ zL I := by
  have := eN_le_zL I I.n le_rfl; rw [← NE_eq] at this; exact this

theorem isFirst_iff_sum (e : ℕ) :
    IsFirst I e ↔ (∑ t ∈ Finset.range e, (if val I t = val I e then (1 : ℤ) else 0)) = 0 := by
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg (h t (Finset.mem_range.1 ht))]
  · intro h t ht he
    have hnn : ∀ s ∈ Finset.range e, 0 ≤ (if val I s = val I e then (1 : ℤ) else 0) := by
      intro s _; split_ifs <;> norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h t (Finset.mem_range.2 ht)
    rw [if_pos he] at this
    norm_num at this

theorem sum_ind_card (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ t ∈ Finset.range N, (if p t then (1 : ℤ) else 0)) = (((Finset.range N).filter p).card : ℤ) := by
  rw [Finset.card_filter]; push_cast; rfl

theorem sum_ind_le (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ t ∈ Finset.range N, (if p t then (1 : ℤ) else 0)).natAbs ≤ N := by
  rw [sum_ind_card, Int.natAbs_natCast]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

def XFF (a : ℕ) : Prop := 110 ≤ a ∧ a ≤ 114

def CFFS (N : ℕ) : ℕ := 2 + forCost N 1 (cIEQ (EVe 112) (EVe 110) + 4) + cIEQ (.v 113) (.c 0)
def CFFP (N : ℕ) : ℕ := forCost N 1 (CFFS N + (1 + 4))

theorem eve_ok (W : ℕ) (hW : WOK I W) (σ : ℕ → ℤ) (ir j : ℕ) (h61 : σ 61 = zArr I 1) (hir : 16 ≤ ir)
    (hj : σ ir = j) (hjN : j < NE I) :
    (EVe ir).ok W σ ∧ ((EVe ir).eval σ) = σ (zArr I 1 + j) := by
  unfold WOK at hW
  have h1 := zArr_lt I 1 (by norm_num)
  have hzs : zS I = zL I + 2 := rfl
  have := NE_le_zL I
  have h1' := zArr_ge I 1
  simp only [EVe, Ex.ok, Ex.eval, h61, hj]
  refine ⟨⟨⟨by norm_num, hir, by omega⟩, by omega⟩, ?_⟩
  rw [show ((zArr I 1 : ℤ) + j).toNat = zArr I 1 + j by omega]

theorem ffp_ht (W : ℕ) (hW : WOK I W) (σ0 : ℕ → ℤ) (hR : RP I σ0) :
    SHT W FFP (· = σ0)
      (fun σ => Fr (fun a => XFF a ∨ (zArr I 4 ≤ a ∧ a < zArr I 4 + NE I)) σ0 σ ∧
        ∀ j < NE I, σ (zArr I 4 + j) = ffZ I j) (CFFP (NE I)) := by
  have hW' := hW
  unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hS4 := zArr_lt I 4 (by norm_num)
  have h4 := zArr_ge I 4
  have hzs : zS I = zL I + 2 := rfl
  have hNE := NE_le_zL I
  have h61 : σ0 61 = zArr I 1 := hR.hG.harr 1 (by norm_num)
  have h64 : σ0 64 = zArr I 4 := hR.hG.harr 4 (by norm_num)
  have hS14 := zArr_disj I 1 4 (by norm_num)
  have h1 := zArr_ge I 1
  apply map_ht 110 111 (.v 41) (.v 64) FFS XFF σ0 (NE I) (zArr I 4) (ffZ I) (CFFS (NE I))
    (by norm_num) (by norm_num) (by unfold XFF; omega) (by unfold XFF; omega)
    (fun a ha => by unfold XFF at ha; omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hf => by
      simp only [Ex.ok, Ex.eval]
      rw [hf 41 (by unfold XFF; omega), hf 64 (by unfold XFF; omega), hR.h41, h64]
      exact ⟨by norm_num, rfl, by norm_num, rfl⟩) (by omega) (by omega) (by omega)
  intro j hj σ hf hσ
  have e61 : σ 61 = zArr I 1 := by rw [hf 61 (by unfold XFF; omega), h61]
  have hv : ∀ t, t < NE I → σ (zArr I 1 + t) = valZ I t := by
    intro t ht; rw [hf _ (by unfold XFF; omega)]; exact hR.hEV t ht

  have hsum := sum_ht (W := W) 112 113 114 (.v 110) FFI (fun a => 112 ≤ a ∧ a ≤ 114) σ j
    (fun t => if val I t = val I j then 1 else 0) (cIEQ (EVe 112) (EVe 110))
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Ex.depth])
    (fun σ' hf' => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf' 110 (by omega), hσ]⟩)
    (by omega)
    (fun t ht => by
      exact lt_of_le_of_lt (sum_ind_le (t + 1) (fun s => val I s = val I j)) (by omega))
    (fun t ht σ' hf' hσ' => by
      have e61' : σ' 61 = zArr I 1 := by rw [hf' 61 (by omega), e61]
      have e110 : σ' 110 = j := by rw [hf' 110 (by omega), hσ]
      obtain ⟨ok1, ev1⟩ := eve_ok I W hW' σ' 112 t e61' (by norm_num) hσ' (by omega)
      obtain ⟨ok2, ev2⟩ := eve_ok I W hW' σ' 110 j e61' (by norm_num) e110 hj
      have hv1 : σ' (zArr I 1 + t) = valZ I t := by rw [hf' _ (by omega)]; exact hv t (by omega)
      have hv2 : σ' (zArr I 1 + j) = valZ I j := by rw [hf' _ (by omega)]; exact hv j hj
      refine (ieq_ht 114 (EVe 112) (EVe 110) (by norm_num) (by simp [EVe, Ex.depth])
        (by simp [EVe, Ex.depth]) σ' ⟨ok1, ok2⟩ hW0).mono (fun _ h => h) ?_ le_rfl
      rintro σ'' rfl
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
      · rw [Function.update_self, ev1, ev2, hv1, hv2]
        simp [valZ])
  have hsum' := hsum.cost_le (T' := 2 + forCost (NE I) 1 (cIEQ (EVe 112) (EVe 110) + 4))
    (by have := forCost_monoN (S := 1) (T := cIEQ (EVe 112) (EVe 110) + 4) (le_of_lt hj); simp only [Ex.size]; omega)
  refine (SHT.seq hsum' ?_).mono (fun _ h => h) (fun _ h => h) (le_of_eq (by rfl))
  apply SHT.of_forall''
  rintro σ' ⟨hf', h113⟩
  refine (ieq_ht 111 (.v 113) (.c 0) (by norm_num) (by simp [Ex.depth]) (by simp [Ex.depth]) σ'
    ⟨by simp [Ex.ok], by simp [Ex.ok]⟩ hW0).mono (fun _ h => h) ?_ le_rfl
  rintro σ'' rfl
  refine ⟨fun a ha => ?_, ?_⟩
  · have : a ≠ 111 := fun e => ha ⟨by unfold XFF; omega, by omega⟩
    rw [Function.update_of_ne this, hf' a (fun h => ha ⟨by unfold XFF; omega, by omega⟩)]
  · rw [Function.update_self]
    simp only [Ex.eval, h113, ffZ]
    by_cases hfst : IsFirst I j
    · rw [if_pos ((isFirst_iff_sum I j).1 hfst), if_pos hfst]
    · rw [if_neg (fun h => hfst ((isFirst_iff_sum I j).2 h)), if_neg hfst]

def XRK (a : ℕ) : Prop := 115 ≤ a ∧ a ≤ 119

def CRKI : ℕ := cILE (EVe 115) (EVe 116) + 9
def CRKS (N : ℕ) : ℕ := 2 + forCost N 1 (CRKI + 4)
def CRKP (N : ℕ) : ℕ := forCost N 1 (CRKS N + (1 + 4))

theorem rk_sum (e : ℕ) :
    (∑ t ∈ Finset.range (NE I),
      ffZ I t * (1 - (if (val I e : ℤ) ≤ (val I t : ℤ) then 1 else 0))) = rkZ I e := by
  have : ∀ t, ffZ I t * (1 - (if (val I e : ℤ) ≤ (val I t : ℤ) then 1 else 0)) =
      if (IsFirst I t ∧ val I t < val I e) then (1 : ℤ) else 0 := by
    intro t
    unfold ffZ
    by_cases h1 : IsFirst I t <;> by_cases h2 : val I t < val I e
    · have : ¬ ((val I e : ℤ) ≤ val I t) := by omega
      simp [h1, h2, this]
    · have : ((val I e : ℤ) ≤ val I t) := by omega
      simp [h1, h2, this]
    · simp [h1]
    · simp [h1]
  simp only [this]
  rw [sum_ind_card, rkZ, rk_eq_first, firstSet, Finset.filter_filter]

theorem rkp_ht (W : ℕ) (hW : WOK I W) (σ0 : ℕ → ℤ) (hR : RP I σ0)
    (hFF : AH I σ0 4 (NE I) (ffZ I)) :
    SHT W RKP (· = σ0)
      (fun σ => Fr (fun a => XRK a ∨ (zArr I 5 ≤ a ∧ a < zArr I 5 + NE I)) σ0 σ ∧
        ∀ j < NE I, σ (zArr I 5 + j) = rkZ I j) (CRKP (NE I)) := by
  have hW' := hW
  unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hS5 := zArr_lt I 5 (by norm_num)
  have h5 := zArr_ge I 5
  have hzs : zS I = zL I + 2 := rfl
  have hNE := NE_le_zL I
  have h61 : σ0 61 = zArr I 1 := hR.hG.harr 1 (by norm_num)
  have h64 : σ0 64 = zArr I 4 := hR.hG.harr 4 (by norm_num)
  have h65 : σ0 65 = zArr I 5 := hR.hG.harr 5 (by norm_num)
  have hS15 := zArr_disj I 1 5 (by norm_num)
  have hS45 := zArr_disj I 4 5 (by norm_num)
  have hS14 := zArr_disj I 1 4 (by norm_num)
  have h1 := zArr_ge I 1
  apply map_ht 115 117 (.v 41) (.v 65) RKS XRK σ0 (NE I) (zArr I 5) (rkZ I) (CRKS (NE I))
    (by norm_num) (by norm_num) (by unfold XRK; omega) (by unfold XRK; omega)
    (fun a ha => by unfold XRK at ha; omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hf => by
      simp only [Ex.ok, Ex.eval]
      rw [hf 41 (by unfold XRK; omega), hf 65 (by unfold XRK; omega), hR.h41, h65]
      exact ⟨by norm_num, rfl, by norm_num, rfl⟩) (by omega) (by omega) (by omega)
  intro j hj σ hf hσ
  have e61 : σ 61 = zArr I 1 := by rw [hf 61 (by unfold XRK; omega), h61]
  have e64 : σ 64 = zArr I 4 := by rw [hf 64 (by unfold XRK; omega), h64]
  have hv : ∀ t, t < NE I → σ (zArr I 1 + t) = valZ I t := by
    intro t ht; rw [hf _ (by unfold XRK; omega)]; exact hR.hEV t ht
  have hff : ∀ t, t < NE I → σ (zArr I 4 + t) = ffZ I t := by
    intro t ht; rw [hf _ (by unfold XRK; omega)]; exact hFF t ht
  have hsum := sum_ht (W := W) 116 117 118 (.v 41) RKI (fun a => 116 ≤ a ∧ a ≤ 119) σ (NE I)
    (fun t => ffZ I t * (1 - (if (val I j : ℤ) ≤ (val I t : ℤ) then 1 else 0))) CRKI
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [Ex.depth])
    (fun σ' hf' => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf' 41 (by omega), hf 41 (by unfold XRK; omega), hR.h41]⟩)
    (by omega)
    (fun t ht => by
      have e := rk_sum I j
      have hb : ∀ s, 0 ≤ ffZ I s * (1 - (if (val I j : ℤ) ≤ (val I s : ℤ) then 1 else 0)) ∧
          ffZ I s * (1 - (if (val I j : ℤ) ≤ (val I s : ℤ) then 1 else 0)) ≤ 1 := by
        intro s; unfold ffZ; split_ifs <;> norm_num
      have h1 := Finset.sum_nonneg (s := Finset.range (t + 1)) (fun s _ => (hb s).1)
      have h2 := Finset.sum_le_sum (s := Finset.range (t + 1)) (fun s _ => (hb s).2)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
      omega)
    (fun t ht σ' hf' hσ' => by
      have e61' : σ' 61 = zArr I 1 := by rw [hf' 61 (by omega), e61]
      have e64' : σ' 64 = zArr I 4 := by rw [hf' 64 (by omega), e64]
      have e115 : σ' 115 = j := by rw [hf' 115 (by omega), hσ]
      obtain ⟨ok1, ev1⟩ := eve_ok I W hW' σ' 115 j e61' (by norm_num) e115 hj
      obtain ⟨ok2, ev2⟩ := eve_ok I W hW' σ' 116 t e61' (by norm_num) hσ' ht
      have hv1 : σ' (zArr I 1 + j) = valZ I j := by rw [hf' _ (by omega)]; exact hv j hj
      have hv2 : σ' (zArr I 1 + t) = valZ I t := by rw [hf' _ (by omega)]; exact hv t ht
      have hf2 : σ' (zArr I 4 + t) = ffZ I t := by rw [hf' _ (by omega)]; exact hff t ht
      have s1 := ile_ht 119 (EVe 115) (EVe 116) (by norm_num) (by simp [EVe, Ex.depth])
        (by simp [EVe, Ex.depth]) σ' ⟨ok1, ok2⟩ hW0
      refine (SHT.seq s1 ?_).mono (fun _ h => h) (fun _ h => h) (le_of_eq (by rfl))
      apply SHT.of_forall''
      intro σ2 hσ2
      have a4 : (((zArr I 4 : ℤ) + (t : ℤ))).toNat = zArr I 4 + t := by omega
      have eA : Ex.eval σ2 ((Ex.v 64).add (Ex.v 116)) = ((zArr I 4 + t : ℕ) : ℤ) := by
        rw [hσ2]; simp only [Ex.eval]
        rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), e64', hσ']; push_cast; ring
      have hW2 : 2 ≤ W := by
        by_contra hh
        have : 2 ^ W ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hx2 : σ2 (zArr I 4 + t) = ffZ I t := by
        rw [hσ2, Function.update_of_ne (by omega)]; exact hf2
      have h119 : σ2 119 = (if Ex.eval σ' (EVe 115) ≤ Ex.eval σ' (EVe 116) then 1 else 0) := by
        rw [hσ2, Function.update_self]
      have s2 := asg_mul01 118 ((Ex.v 64).add (Ex.v 116)) 119 σ2 (by norm_num) (by norm_num)
        (by simp [Ex.depth])
        ⟨⟨by simp [Ex.ok], by simp [Ex.ok], by have := eA; simp only [Ex.eval] at this ⊢; rw [this]; omega⟩,
          by rw [eA]; omega⟩
        (by rw [eA, Int.toNat_natCast, hx2]; unfold ffZ; split_ifs <;> simp)
        (by rw [h119]; split_ifs <;> simp) hW2
      refine s2.mono (fun _ h => h) ?_ (by simp [Ex.size])
      rintro σ3 rfl
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), hσ2, Function.update_of_ne (by omega)]
      · rw [Function.update_self, eA, Int.toNat_natCast, hx2, h119, ev1, ev2, hv1, hv2]; simp [valZ])
  refine hsum.mono (fun _ h => h) ?_ (by unfold CRKS; simp only [Ex.size]; omega)
  rintro σ' ⟨hf', h117⟩
  refine ⟨fun a ha => hf' a (fun h => ha ⟨by unfold XRK; omega, by omega⟩), ?_⟩
  rw [h117, rk_sum]

def XDC (a : ℕ) : Prop := a = 42 ∨ a = 120 ∨ a = 121

def CDCP (N : ℕ) : ℕ := 2 + forCost N 1 (5 + 4)

theorem dcp_ht (W : ℕ) (hW : WOK I W) (σ0 : ℕ → ℤ) (hR : RP I σ0)
    (hFF : AH I σ0 4 (NE I) (ffZ I)) :
    SHT W DCP (· = σ0) (fun σ => Fr XDC σ0 σ ∧ σ 42 = DC I) (CDCP (NE I)) := by
  have hW' := hW
  unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hS4 := zArr_lt I 4 (by norm_num)
  have h4 := zArr_ge I 4
  have hzs : zS I = zL I + 2 := rfl
  have hNE := NE_le_zL I
  have h64 : σ0 64 = zArr I 4 := hR.hG.harr 4 (by norm_num)
  have hsum := sum_ht (W := W) 120 42 121 (.v 41) DCI XDC σ0 (NE I) (ffZ I) 5
    (by norm_num) (by norm_num) (by norm_num) (by unfold XDC; omega) (by unfold XDC; omega)
    (by unfold XDC; omega) (by omega) (by omega) (by simp [Ex.depth])
    (fun σ hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 41 (by unfold XDC; omega), hR.h41]⟩)
    (by omega)
    (fun t ht => by
      have := sum_ind_le (t + 1) (IsFirst I)
      unfold ffZ; omega)
    (fun t ht σ hf hσ => by
      apply SHT.asg (by simp [Ex.depth])
      intro σ' hσ'
      rw [hσ']
      have e64 : σ 64 = zArr I 4 := by rw [hf 64 (by unfold XDC; omega), h64]
      have a4 : (((zArr I 4 : ℤ) + (t : ℤ))).toNat = zArr I 4 + t := by omega
      refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, fun a ha => ?_, ?_⟩
      · simp only [Ex.eval, e64, hσ]; omega
      · simp only [Ex.eval, e64, hσ]; omega
      · rw [Function.update_of_ne (by unfold XDC at ha; omega)]
      · simp only [Function.update_self, Ex.eval, e64, hσ, a4]
        rw [hf _ (by unfold XDC; omega)]; exact hFF t ht)
  refine hsum.mono (fun _ h => h) ?_ (by unfold CDCP; simp only [Ex.size]; omega)
  rintro σ ⟨hf, h42⟩
  refine ⟨hf, ?_⟩
  rw [h42, DC_eq_first, firstSet, Finset.card_filter]
  unfold ffZ; push_cast; rfl

structure Base (σ : ℕ → ℤ) : Prop where
  hR : RP I σ
  hFF : AH I σ 4 (NE I) (ffZ I)
  hRK : AH I σ 5 (NE I) (rkZ I)
  h42 : σ 42 = DC I

def BaseA (a : ℕ) : Prop :=
  GBa I a ∨ a = 40 ∨ a = 41 ∨ a = 42 ∨ Slot I 1 a ∨ Slot I 2 a ∨ Slot I 3 a ∨ Slot I 4 a ∨ Slot I 5 a

theorem RP.fr {σ0 σ : ℕ → ℤ} (h : RP I σ0) {X : ℕ → Prop} (hf : Fr X σ0 σ)
    (hX : ∀ a, X a → ¬ GBa I a ∧ a ≠ 40 ∧ a ≠ 41 ∧ ¬ Slot I 1 a ∧ ¬ Slot I 2 a ∧ ¬ Slot I 3 a) :
    RP I σ := by
  have hNE := NE_le_zL I
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  refine ⟨h.hG.fr I hf (fun a ha => (hX a ha).1), ?_, ?_, h.hEV.fr I hf ?_, h.hEO.fr I hf ?_, h.hSZ.fr I hf ?_⟩
  · rw [hf 40 (fun h' => (hX 40 h').2.1 rfl)]; exact h.h40
  · rw [hf 41 (fun h' => (hX 41 h').2.2.1 rfl)]; exact h.h41
  · intro a ha; have := (hX a ha).2.2.2.1; unfold Slot at this; omega
  · intro a ha; have := (hX a ha).2.2.2.2.1; unfold Slot at this; omega
  · intro a ha; have := (hX a ha).2.2.2.2.2; unfold Slot at this; omega

theorem Base.fr {σ0 σ : ℕ → ℤ} (h : Base I σ0) {X : ℕ → Prop} (hf : Fr X σ0 σ)
    (hX : ∀ a, X a → ¬ BaseA I a) : Base I σ := by
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  refine ⟨h.hR.fr I hf (fun a ha => ?_), h.hFF.fr I hf (fun a ha => ?_), h.hRK.fr I hf (fun a ha => ?_), ?_⟩
  · have := hX a ha; unfold BaseA at this; tauto
  · have := hX a ha; unfold BaseA Slot at this; omega
  · have := hX a ha; unfold BaseA Slot at this; omega
  · rw [hf 42 (fun h' => hX 42 h' (by unfold BaseA; tauto))]; exact h.h42

def XREN (a : ℕ) : Prop := (110 ≤ a ∧ a ≤ 121) ∨ a = 42 ∨ Slot I 4 a ∨ Slot I 5 a

def CREN (N : ℕ) : ℕ := CFFP N + (CRKP N + CDCP N)

theorem rename_ht (W : ℕ) (hW : WOK I W) (σ0 : ℕ → ℤ) (hR : RP I σ0) :
    SHT W RENAME (· = σ0) (fun σ => Fr (XREN I) σ0 σ ∧ Base I σ) (CREN (NE I)) := by
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have h4 := zArr_ge I 4
  have h14 := zArr_disj I 3 4 (by norm_num)
  have h45 := zArr_disj I 4 5 (by norm_num)
  have h1 := zArr_disj I 0 1 (by norm_num)
  have h12 := zArr_disj I 1 2 (by norm_num)
  have h23 := zArr_disj I 2 3 (by norm_num)
  have h0 := zArr_ge I 0
  have hb : ∀ a, (110 ≤ a ∧ a ≤ 121) → ¬ GBa I a ∧ a ≠ 40 ∧ a ≠ 41 ∧ ¬ Slot I 1 a ∧ ¬ Slot I 2 a ∧ ¬ Slot I 3 a := by
    intro a ha; unfold GBa Slot; omega
  have s1 := ffp_ht I W hW σ0 hR
  refine SHT.seq s1 ?_
  apply SHT.of_forall''
  rintro σ1 ⟨hf1, hff⟩
  have hR1 : RP I σ1 := hR.fr I hf1 (fun a ha => by
    unfold XFF at ha; unfold GBa Slot; omega)
  have s2 := rkp_ht I W hW σ1 hR1 hff
  refine SHT.seq s2 ?_
  apply SHT.of_forall''
  rintro σ2 ⟨hf2, hrk⟩
  have hR2 : RP I σ2 := hR1.fr I hf2 (fun a ha => by
    unfold XRK at ha; unfold GBa Slot; omega)
  have hff2 : AH I σ2 4 (NE I) (ffZ I) := by
    intro j hj; rw [hf2 _ (by unfold XRK; omega)]; exact hff j hj
  have s3 := dcp_ht I W hW σ2 hR2 hff2
  refine s3.mono (fun _ h => h) ?_ le_rfl
  rintro σ3 ⟨hf3, h42⟩
  have hR3 : RP I σ3 := hR2.fr I hf3 (fun a ha => by
    unfold XDC at ha; unfold GBa Slot; omega)
  refine ⟨fun a ha => ?_, hR3, fun j hj => ?_, fun j hj => ?_, h42⟩
  · unfold XREN Slot at ha
    rw [hf3 a (by unfold XDC; omega), hf2 a (by unfold XRK; omega), hf1 a (by unfold XFF; omega)]
  · rw [hf3 _ (by unfold XDC; omega)]; exact hff2 j hj
  · rw [hf3 _ (by unfold XDC; omega)]; exact hrk j hj

end

end KColoringFaster.ListBootstrap.BS
end


