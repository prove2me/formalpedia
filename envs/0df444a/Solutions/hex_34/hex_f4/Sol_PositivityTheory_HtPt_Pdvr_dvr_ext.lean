-- Prove2me | solution 1 for PositivityTheory.HtPt.Pdvr.dvr_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:15.19049+00:00
-- url     : https://prove2.me/submissions/dc224c60-d366-4456-8205-3dd03de85b76

import Mathlib
import Definitions.hex_57.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PdvrExt
import Theorems.hex_c3.hex_09.Thm_PositivityTheory_HtPt_Pdvr_exists_splits
import Theorems.hex_e5.hex_dc.Thm_PositivityTheory_HtPt_Pdvr_exists_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pdvr
open Polynomial IsLocalRing
namespace PositivityTheory.HtPt.Pdvr
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (l : Type)
    [Field l] [Algebra (IsLocalRing.ResidueField V) l]
    [FiniteDimensional (IsLocalRing.ResidueField V) l],
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (f : V →+* R) (_ : IsLocalHom f) (s : l →+* IsLocalRing.ResidueField R),
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧ Function.Injective f ∧
        s.comp (algebraMap _ l) = IsLocalRing.ResidueField.map f := by
  intro V _ _ _ l _ _ _
  let b := Module.finBasis (ResidueField V) l
  let q : (ResidueField V)[X] := ∏ i, minpoly (ResidueField V) (b i)
  have hint : ∀ x : l, IsIntegral (ResidueField V) x := fun x => Algebra.IsIntegral.isIntegral x
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => minpoly.ne_zero (hint _)
  obtain ⟨S, _, _, _, f, _, hf, hs⟩ := exists_splits _ V q rfl
  obtain ⟨R, _, _, _, g, _, hR, hg⟩ := exists_complete S
  have hs' : (q.map (ResidueField.map (g.comp f))).Splits := by
    rw [ResidueField.map_comp, ← Polynomial.map_map]
    exact hs.map _
  let : Algebra (ResidueField V) (ResidueField R) := (ResidueField.map (g.comp f)).toAlgebra
  have htop : IntermediateField.adjoin (ResidueField V) (Set.range b) = ⊤ := by
    rw [IntermediateField.adjoin_eq_top_iff, eq_top_iff]
    intro x _
    have : x ∈ Submodule.span (ResidueField V) (Set.range b) := by
      rw [b.span_eq]
      trivial
    exact Algebra.span_le_adjoin _ _ this
  obtain ⟨s⟩ : Nonempty (l →ₐ[ResidueField V] ResidueField R) := by
    refine IntermediateField.nonempty_algHom_of_adjoin_splits ?_ htop
    rintro _ ⟨i, rfl⟩
    refine ⟨hint _, ?_⟩
    exact hs'.of_dvd (Polynomial.map_ne_zero hq0)
      (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  exact ⟨R, inferInstance, inferInstance, inferInstance, g.comp f, inferInstance, s.toRingHom,
    hR, hg.comp hf, s.comp_algebraMap⟩
end PositivityTheory.HtPt.Pdvr
