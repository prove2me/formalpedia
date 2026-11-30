-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:10.785133+00:00
-- url     : https://prove2.me/submissions/e28ded2e-d824-4586-9746-eb9146ec5033

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_05.hex_6d.Thm_SeymourMFMC_Binary_claim_5_9

namespace SeymourMFMC.Binary

private lemma c510_card_image_le {β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset β) (φ : β → γ) (ψ : β → δ)
    (h : ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b → φ a = φ b) :
    (s.image φ).card ≤ (s.image ψ).card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · simp
  let g : δ → γ := fun P => if hP : ∃ a ∈ s, ψ a = P then φ hP.choose else φ a0
  have hgs : s.image φ = (s.image ψ).image g := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨ψ a, ⟨a, ha, rfl⟩, ?_⟩
      have hP : ∃ b ∈ s, ψ b = ψ a := ⟨a, ha, rfl⟩
      simp only [g, dif_pos hP]
      exact h _ hP.choose_spec.1 a ha hP.choose_spec.2
    · rintro ⟨P, ⟨a, ha, rfl⟩, rfl⟩
      have hP : ∃ b ∈ s, ψ b = ψ a := ⟨a, ha, rfl⟩
      refine ⟨hP.choose, hP.choose_spec.1, ?_⟩
      simp only [g, dif_pos hP]
  rw [hgs]; exact Finset.card_image_le

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) : ¬ IsInitial L x := by
  intro hinit
  have hc := hL.clutter
  have hb := hL.binary
  obtain ⟨B, hB, hxB, hBpar⟩ := claim_5_9 L hL x hx
  set K := contraction L {x} with hKdef
  have hcK : IsClutter K := contraction_isClutter L {x}
  have hbK : IsBinary K := contraction_isBinary hb {x}
  have hKne : K ≠ {∅} := by
    intro hK
    have h0 : (∅ : Finset α) ∈ K := by rw [hK]; exact Finset.mem_singleton_self _
    obtain ⟨⟨A0, hA0, hA0e⟩, -⟩ := mem_contraction.mp h0
    obtain ⟨y, hy⟩ := blocker_meets hB hA0
    rw [Finset.mem_inter] at hy
    have : y ∈ A0 \ {x} := by
      by_cases hyx : y = x
      · subst hyx; exact absurd hy.2 hxB
      · exact Finset.mem_sdiff.mpr ⟨hy.1, by simpa using hyx⟩
    rw [← hA0e] at this; simp at this
  have hBK : ∀ {B' : Finset α}, B' ∈ blocker L → x ∉ B' → B' ∈ blocker K := fun hB' hx' =>
    mem_blocker_contraction.mpr ⟨hB', Finset.disjoint_singleton_right.mpr hx'⟩
  have hnoint : ∀ u ∈ ground L, u ∉ point L x → ∃ B' ∈ mb L, u ∈ B' ∧ x ∉ B' := by
    intro u hu hupx
    by_contra hne
    push Not at hne
    exact hinit.2 u hu ⟨hu, hx, hne, fun h => hupx (mem_point_comm hc hb hu h)⟩
  have hdisj : ∀ y ∈ ground K, y ∉ point L x := by
    intro y hy hypx
    obtain ⟨A', hA', hyA'⟩ := mem_ground.mp hy
    obtain ⟨B', hB', hAB'⟩ := exists_blocker_inter_eq_singleton hcK hA' hyA'
    have hyB' : y ∈ B' := by
      have : y ∈ A' ∩ B' := by rw [hAB']; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp this).2
    obtain ⟨hB'L, hB'd⟩ := mem_blocker_contraction.mp hB'
    have hiff := ((mem_point_iff hc hb hx).mp hypx).2 B' hB'L
    exact Finset.disjoint_singleton_right.mp hB'd (hiff.mpr hyB')
  have hgK : ∀ y ∈ ground K, y ∈ ground L := fun y hy =>
    (Finset.mem_sdiff.mp (ground_contraction_subset L {x} hy)).1
  -- an element outside ⟨x⟩
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx
  obtain ⟨y0, hy0⟩ := blocker_meets hB hA
  rw [Finset.mem_inter] at hy0
  have hy0G : y0 ∈ ground L := subset_ground hA hy0.1
  have hy0px : y0 ∉ point L x := fun h =>
    hxB ((((mem_point_iff hc hb hx).mp h).2 B hB).mpr hy0.2)
  obtain ⟨B1, hB1mb, -, hxB1⟩ := hnoint y0 hy0G hy0px
  obtain ⟨hB1, hB1c⟩ := mem_mb.mp hB1mb
  have hneK : (blocker K).Nonempty := blocker_nonempty hcK hKne
  have htauK : tau K = tau L := by
    obtain ⟨Bk, hBkmb, -⟩ := exists_mem_mb hneK
    obtain ⟨hBk, hBkc⟩ := mem_mb.mp hBkmb
    have h1 := tau_le_card (mem_blocker_contraction.mp hBk).1
    have h2 := tau_le_card (hBK hB1 hxB1)
    omega
  have hQ6K : ¬ HasQ6Minor K := by
    rintro ⟨L', hm, f, hf⟩
    exact hL.noQ6 ⟨L', Relation.ReflTransGen.head ⟨{x}, Or.inr rfl⟩ hm, f, hf⟩
  have hnpts : npts K < npts L := by
    unfold npts
    have h1 : ((ground K).image (point K)).card ≤ ((ground K).image (point L)).card := by
      refine c510_card_image_le _ _ _ (fun a ha b hb' hab => ?_)
      have hbpa : b ∈ point L a := hab ▸ mem_point_self L b
      have hbKa : b ∈ point K a := by
        refine (mem_point_iff hcK hbK ha).mpr ⟨hb', fun B' hB' => ?_⟩
        exact ((mem_point_iff hc hb (hgK a ha)).mp hbpa).2 B' (mem_blocker_contraction.mp hB').1
      exact (point_eq_of_mem hcK hbK ha hbKa).symm
    have h2 : (ground K).image (point L) ⊂ (ground L).image (point L) := by
      rw [Finset.ssubset_iff_of_subset (Finset.image_subset_image (fun y hy => hgK y hy))]
      refine ⟨point L x, Finset.mem_image_of_mem _ hx, fun hmem => ?_⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      have : x ∈ point L y := hyx ▸ mem_point_self L x
      exact hdisj y hy (mem_point_comm hc hb (hgK y hy) this)
    exact lt_of_le_of_lt h1 (Finset.card_lt_card h2)
  have hMK := hL.smaller_mengerian K hcK hbK hQ6K hnpts
  have hPK : PacksW K (fun _ => 1) := (hMK.resolve_left hKne) _
  obtain ⟨q, hq, hval⟩ := (packsW_iff hneK).mp hPK
  have hcrit : CritW K (fun _ => 1) := by
    intro u hu _
    obtain ⟨B', hB'mb, huB', hxB'⟩ := hnoint u (hgK u hu) (hdisj u hu)
    obtain ⟨hB', hB'c⟩ := mem_mb.mp hB'mb
    refine ⟨B', hBK hB' hxB', huB', ?_⟩
    rw [tauW_one, htauK]; simpa using hB'c
  have hload := load_eq_of_packsW_critW hq hval hcrit
  have hBK' := hBK hB hxB
  have hBsub := blocker_subset_ground hBK'
  have hmod := sum_load_mod_two hbK q hBK'
  rw [Finset.sum_congr rfl (fun u hu => hload u (hBsub hu)), hval, tauW_one, htauK] at hmod
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hmod
  exact hBpar hmod

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) : ¬ IsInitial L x := by
  exact SeymourMFMC.Binary.solution_inner L hL x hx
