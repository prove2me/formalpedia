-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:11.224179+00:00
-- url     : https://prove2.me/submissions/706b0919-8af2-4c39-8422-ecd937a8fe11

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Theorems.hex_5e.hex_e1.Thm_PositivityTheory_Xgf_OntoKer_P_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {P : D.La →+ (Fin g → ℂ)}
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (hP : IsPeriod D ty P) (b : Fin g → Bool) (a : ∀ k, PureType.lat hP (sgnRt H (b k))) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ y : D.La, N • y ∈ Submodule.span (OK H) (Set.range fun k => (a k : D.La))) :
    Submodule.span ℂ (Set.range fun k => P (a k)) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun k => P (a k)) with hW
  have hmem : ∀ y, P y ∈ W := by
    intro y
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OK H)).1 (hN y)
    have h1 : P (N • y) ∈ W := by
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [Subalgebra.smul_def, P_smul hP (a k) (c k)]
      exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ] at h1
    have h2 := W.smul_mem ((N : ℂ)⁻¹) h1
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN0.ne'), one_smul] at h2
  have hR : Submodule.span ℝ (Set.range P) ≤ W.restrictScalars ℝ :=
    Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact hmem y)
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ Submodule.span ℝ (Set.range P) := by
    rw [hP.2.2.2.1]
    trivial
  exact hR hz
end PositivityTheory.Xgf.OntoKer
