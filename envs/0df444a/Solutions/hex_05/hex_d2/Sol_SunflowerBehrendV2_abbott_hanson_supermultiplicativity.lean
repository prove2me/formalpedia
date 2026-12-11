-- Prove2me | solution 1 for SunflowerBehrendV2.abbott_hanson_supermultiplicativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:56:44.150852+00:00
-- url     : https://prove2.me/submissions/b91d58d1-6f8f-40a3-8f6f-d21e49c3f903

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_89.hex_f4.Thm_SunflowerBehrendV2_mem_familyProduct
import Theorems.hex_4f.hex_6f.Thm_SunflowerBehrendV2_mem_shiftSet
import Theorems.hex_a1.hex_17.Thm_SunflowerBehrendV2_nodup_same_length_subset_eq
import Theorems.hex_29.hex_de.Thm_SunflowerBehrendV2_projLeft_prod
import Theorems.hex_66.hex_32.Thm_SunflowerBehrendV2_projRight_prod

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {r U k l : Nat} {F G : List (List Nat)}
    (hFU : ∀ A ∈ F, ∀ x ∈ A, x < U)
    (hFk : AllUniform k F) (_hGl : AllUniform l G)
    (hFfree : SunflowerFree r F) (hGfree : SunflowerFree r G) :
    SunflowerFree r (familyProduct U F G) := by
  intro P hP_in hSF
  rcases hSF with ⟨hPlen, hPdist, ⟨C, hC⟩⟩
  let PA := P.map (projLeft U)
  let PB := P.map (projRight U)
  have hPA_in : ∀ A ∈ PA, A ∈ F := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨S, hSP, rfl⟩
    rcases mem_familyProduct.mp (hP_in S hSP) with ⟨A₀, hA₀, B₀, _, rfl⟩
    rw [projLeft_prod (hFU A₀ hA₀)]
    exact hA₀
  have hPB_in : ∀ B ∈ PB, B ∈ G := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨S, hSP, rfl⟩
    rcases mem_familyProduct.mp (hP_in S hSP) with ⟨A₀, hA₀, B₀, hB₀, rfl⟩
    rw [projRight_prod (hFU A₀ hA₀)]
    exact hB₀
  have hmem_split : ∀ (i : Nat) (hi : i < P.length),
      (∀ x, x ∈ PA.get ⟨i, by simp [PA, hi]⟩ ↔ x ∈ P.get ⟨i, hi⟩ ∧ x < U) ∧
      (∀ y, y ∈ PB.get ⟨i, by simp [PB, hi]⟩ ↔ (y + U) ∈ P.get ⟨i, hi⟩) := by
    intro i hi
    have hSi := hP_in (P.get ⟨i, hi⟩) (List.get_mem P ⟨i, hi⟩)
    rcases mem_familyProduct.mp hSi with ⟨A₀, hA₀, B₀, _, hSeq⟩
    have hA₀U := hFU A₀ hA₀
    have hgetA : PA.get ⟨i, by simp [PA, hi]⟩ = A₀ := by
      simp only [PA, List.get_eq_getElem, List.getElem_map]
      have : P[i]'hi = A₀ ++ shiftSet U B₀ := by simpa [List.get_eq_getElem] using hSeq
      rw [this, projLeft_prod hA₀U]
    have hgetB : PB.get ⟨i, by simp [PB, hi]⟩ = B₀ := by
      simp only [PB, List.get_eq_getElem, List.getElem_map]
      have : P[i]'hi = A₀ ++ shiftSet U B₀ := by simpa [List.get_eq_getElem] using hSeq
      rw [this, projRight_prod hA₀U]
    rw [hgetA, hgetB, hSeq]
    constructor
    · intro x
      constructor
      · intro hx; exact ⟨List.mem_append_left _ hx, hA₀U x hx⟩
      · rintro ⟨hmem, hlt⟩
        rcases List.mem_append.mp hmem with h1 | h2
        · exact h1
        · rcases mem_shiftSet.mp h2 with ⟨y, _, hy⟩; omega
    · intro y
      constructor
      · intro hy; exact List.mem_append_right _ (mem_shiftSet.mpr ⟨y, hy, rfl⟩)
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · have := hA₀U (y + U) h1; omega
        · rcases mem_shiftSet.mp h2 with ⟨z, hz, hzy⟩
          have : z = y := by omega
          subst this; exact hz
  -- Case split: are all PA[i] pairwise distinct, or do some two indices i0 != j0 have setEq PA[i0] PA[j0]?
  by_cases hAllDistA :
      ∀ i j (hi : i < PA.length) (hj : j < PA.length), i ≠ j →
        ¬ setEq (PA.get ⟨i, hi⟩) (PA.get ⟨j, hj⟩)
  · -- PA is an r-sunflower in F! Contradiction with hFfree!
    apply hFfree PA hPA_in
    refine ⟨by simp [PA, hPlen], hAllDistA, ⟨fun x => C x ∧ x < U, ?_⟩⟩
    intro i j hi hj hne x
    have hiP : i < P.length := by simpa [PA] using hi
    have hjP : j < P.length := by simpa [PA] using hj
    have hsi := (hmem_split i hiP).1 x
    have hsj := (hmem_split j hjP).1 x
    have hCij := hC i j hiP hjP hne x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := hsi.mp h1
      have h2' := hsj.mp h2
      exact ⟨hCij.mp ⟨h1'.1, h2'.1⟩, h1'.2⟩
    · rintro ⟨hCx, hlt⟩
      rcases hCij.mpr hCx with ⟨h1, h2⟩
      exact ⟨hsi.mpr ⟨h1, hlt⟩, hsj.mpr ⟨h2, hlt⟩⟩
  · -- Some i0 != j0 have setEq PA[i0] PA[j0]; because every PA[t] is k-uniform and
    -- every pairwise intersection equals C ∩ [0..U-1], ALL PA[t] must equal PA[i0],
    -- hence all PB[t] must be pairwise distinct and form an r-sunflower in G!
    have hExistsEq : ∃ i0 : Nat, ∃ j0 : Nat, ∃ hi0 : i0 < P.length, ∃ hj0 : j0 < P.length,
        i0 ≠ j0 ∧ setEq (PA.get ⟨i0, by simp [PA, hi0]⟩) (PA.get ⟨j0, by simp [PA, hj0]⟩) := by
      by_cases h : ∃ i0 : Nat, ∃ j0 : Nat, ∃ hi0 : i0 < P.length, ∃ hj0 : j0 < P.length,
          i0 ≠ j0 ∧ setEq (PA.get ⟨i0, by simp [PA, hi0]⟩) (PA.get ⟨j0, by simp [PA, hj0]⟩)
      · exact h
      · exfalso
        apply hAllDistA
        intro i j hi hj hne heq
        have hiP : i < P.length := by simpa [PA] using hi
        have hjP : j < P.length := by simpa [PA] using hj
        exact h ⟨i, j, hiP, hjP, hne, heq⟩
    rcases hExistsEq with ⟨i0, j0, hi0, hj0, hne0, heq0⟩
    -- Prove every PA[t] has setEq (PA[t]) (PA[i0])!
    have hAllEqA : ∀ (t : Nat) (ht : t < P.length),
        setEq (PA.get ⟨t, by simp [PA, ht]⟩) (PA.get ⟨i0, by simp [PA, hi0]⟩) := by
      intro t ht
      by_cases ht0 : t = i0
      · subst ht0; intro x; exact Iff.rfl
      · -- PA[i0] = PA[i0] ∩ PA[j0] = C ∩ [0..U-1] = PA[i0] ∩ PA[t] ⊆ PA[t]
        have hsub : ∀ x ∈ PA.get ⟨i0, by simp [PA, hi0]⟩, x ∈ PA.get ⟨t, by simp [PA, ht]⟩ := by
          intro x hx
          have hx_j0 : x ∈ PA.get ⟨j0, by simp [PA, hj0]⟩ := (heq0 x).mp hx
          have h1 := ((hmem_split i0 hi0).1 x).mp hx
          have h2 := ((hmem_split j0 hj0).1 x).mp hx_j0
          have hCx : C x := (hC i0 j0 hi0 hj0 hne0 x).mp ⟨h1.1, h2.1⟩
          have h3 := (hC t i0 ht hi0 ht0 x).mpr hCx
          exact ((hmem_split t ht).1 x).mpr ⟨h3.1, h1.2⟩
        have hAi0_u := hFk _ (hPA_in _ (List.get_mem PA ⟨i0, by simp [PA, hi0]⟩))
        have hAt_u := hFk _ (hPA_in _ (List.get_mem PA ⟨t, by simp [PA, ht]⟩))
        have heq_i0_t := nodup_same_length_subset_eq hAi0_u.1 hAt_u.1 (by omega) hsub
        intro x; exact (heq_i0_t x).symm
    -- Now PB must be pairwise distinct and form an r-sunflower in G!
    apply hGfree PB hPB_in
    refine ⟨by simp [PB, hPlen], ?_, ⟨fun y => C (y + U), ?_⟩⟩
    · intro i j hi hj hne heqB
      have hiP : i < P.length := by simpa [PB] using hi
      have hjP : j < P.length := by simpa [PB] using hj
      apply hPdist i j hiP hjP hne
      intro x
      by_cases hlt : x < U
      · have hAeq : setEq (PA.get ⟨i, by simp [PA, hiP]⟩) (PA.get ⟨j, by simp [PA, hjP]⟩) := by
          intro z
          exact Iff.trans (hAllEqA i hiP z) (hAllEqA j hjP z).symm
        have hi1 := (hmem_split i hiP).1 x
        have hj1 := (hmem_split j hjP).1 x
        constructor
        · intro hx; exact (hj1.mp ((hAeq x).mp (hi1.mpr ⟨hx, hlt⟩))).1
        · intro hx; exact (hi1.mp ((hAeq x).mpr (hj1.mpr ⟨hx, hlt⟩))).1
      · have hge : U ≤ x := by omega
        have hx_eq : (x - U) + U = x := Nat.sub_add_cancel hge
        have hi2 := (hmem_split i hiP).2 (x - U)
        have hj2 := (hmem_split j hjP).2 (x - U)
        rw [hx_eq] at hi2 hj2
        constructor
        · intro hx; exact hj2.mp ((heqB (x - U)).mp (hi2.mpr hx))
        · intro hx; exact hi2.mp ((heqB (x - U)).mpr (hj2.mpr hx))
    · intro i j hi hj hne y
      have hiP : i < P.length := by simpa [PB] using hi
      have hjP : j < P.length := by simpa [PB] using hj
      have hi2 := (hmem_split i hiP).2 y
      have hj2 := (hmem_split j hjP).2 y
      have hCij := hC i j hiP hjP hne (y + U)
      constructor
      · rintro ⟨h1, h2⟩; exact hCij.mp ⟨hi2.mp h1, hj2.mp h2⟩
      · intro hCy
        rcases hCij.mpr hCy with ⟨h1, h2⟩
        exact ⟨hi2.mpr h1, hj2.mpr h2⟩
