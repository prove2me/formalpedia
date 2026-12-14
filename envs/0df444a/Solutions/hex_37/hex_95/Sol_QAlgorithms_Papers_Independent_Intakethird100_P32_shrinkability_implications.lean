-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P32.shrinkability_implications
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:18.917628+00:00
-- url     : https://prove2.me/submissions/105f7b84-d3bc-4eb1-a58d-52ce681df2fe

import Definitions.hex_ba.hex_26.Def_QAlgorithms_Papers_Independent_Intakethird100_P32

universe u

open Set Topology QAlgorithms.Papers.Independent.Intakethird100.P32

private theorem univ_compactlyGenerated (Y : Type u) [TopologicalSpace Y]
    [CompactlyGeneratedSpace Y] : CompactlyGeneratedSpace (univ : Set Y) := by
  let e := (Homeomorph.Set.univ Y).symm
  exact compactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

private theorem kelley_of_shrinkable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactlyGeneratedSpace Y] [CompactlyGeneratedSpace Z] {g : Y → Z}
    (h : ShrinkableMap g) : KelleyShrinkable g := by
  unfold KelleyShrinkable
  dsimp only
  rw [← eq_compactlyGenerated.{u} (X := Y), ← eq_compactlyGenerated.{u} (X := Z)]
  exact h

theorem solution (X B : Type u) [TopologicalSpace X]
    [TopologicalSpace B] [T2Space X] [T2Space B]
    [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace B] (f : C(X, B)) :
    (ShrinkableMap f → ∃ e : ContinuousMap.HomotopyEquiv X B, ∀ x, e x = f x) ∧
    (ShrinkableMap f → LocallyShrinkableMap f) ∧
    (LocallyShrinkableMap f → CGLocallyShrinkableMap f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, s, hs, H, h₀, h₁, _⟩
    have hfs : f.comp s = ContinuousMap.id B := ContinuousMap.ext hs
    refine ⟨⟨f, s, ⟨⟨H, h₀, h₁⟩⟩, ?_⟩, fun _ => rfl⟩
    rw [hfs]
  · rintro ⟨hf, s, hs, H, h₀, h₁, hbase⟩
    refine ⟨hf, PUnit, fun _ => univ, ?_, ?_⟩
    · exact ⟨fun _ => isOpen_univ, fun b => ⟨PUnit.unit, mem_univ b⟩⟩
    intro _
    change KelleyShrinkable (fun x : (univ : Set X) => (⟨f x.val, mem_univ _⟩ : (univ : Set B)))
    have := univ_compactlyGenerated X
    have := univ_compactlyGenerated B
    apply kelley_of_shrinkable
    refine ⟨(hf.comp continuous_subtype_val).subtype_mk _,
      ⟨fun b => ⟨s b.val, mem_univ _⟩, (s.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun b => Subtype.ext (hs b.val),
      ⟨fun p => ⟨H (p.1, p.2.val), mem_univ _⟩, ?_⟩,
      fun x => Subtype.ext (h₀ x.val), fun x => Subtype.ext (h₁ x.val),
      fun t x => Subtype.ext (hbase t x.val)⟩
    exact (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · rintro ⟨hf, A, U, ⟨hopen, hcover⟩, hres⟩
    refine ⟨hf, A, U, ?_, hres⟩
    intro K hK
    obtain ⟨J, hJ⟩ := hK.elim_finite_subcover U hopen (fun b _ => mem_iUnion.mpr (hcover b))
    refine ⟨J, fun x => ?_⟩
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hJ x.property)
    refine ⟨a, ha, ?_⟩
    rw [((hopen a).preimage continuous_subtype_val).interior_eq]
    exact hx
