-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.CvRule.eq_cspB_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:50:31.091188+00:00
-- url     : https://prove2.me/submissions/54c6a488-8cb3-4532-a1c2-c0729e0dd444

import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_88.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSectionsStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectors
import Definitions.hex_8b.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlatOnModelExistsRulSections
import Theorems.hex_af.hex_3a.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_idem
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec
import Theorems.hex_f5.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_eq_zero_of_fields
import Theorems.hex_41.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_range_fpt_subset_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.CvRule
open GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Br.CvRule
theorem _root_.solution {C : Set (Xo.XF c)} (hC : IsClopen C) (e : Formalism.L2.Pj.Rul Xo c)
    (he : ∀ (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) (F : Type) [Field F] (ψ : p.R →+* F),
      (¬ Set.range (fpt z ψ) ⊆ C → ψ (e p z) = 0) ∧ (Set.range (fpt z ψ) ⊆ C → ψ (e p z) = 1)) :
    e = Formalism.L2.Pj.CompSplitPfB.cspB_rule Xo c C hC := by
  funext p z
  haveI : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced _).1 p.rad
  refine sub_eq_zero.1 (eq_zero_of_fields _ fun F _ ψ => ?_)
  have hsp := Formalism.L2.Pj.CompSplitPfB.cspB_idem_spec C hC z.x z.x_over (kerPt ψ)
  have hid := Formalism.L2.Pj.CompSplitPfB.cspB_idem_idem C hC z.x z.x_over
  have hl : Formalism.L2.Pj.CompSplitPfB.cspB_lift z.x z.x_over = frPtF z := rfl
  rw [hl, ← range_fpt_subset_iff] at hsp
  have hi : Formalism.L2.Pj.CompSplitPfB.cspB_rule Xo c C hC p z =
      Formalism.L2.Pj.CompSplitPfB.cspB_idem C hC z.x z.x_over := rfl
  rw [hi, map_sub]
  set i := Formalism.L2.Pj.CompSplitPfB.cspB_idem C hC z.x z.x_over
  have hker : i ∉ (kerPt ψ).asIdeal ↔ ψ i ≠ 0 := Iff.rfl
  rw [hker] at hsp
  have h01 : ψ i = 0 ∨ ψ i = 1 := IsIdempotentElem.iff_eq_zero_or_one.1 (hid.map ψ)
  by_cases hr : Set.range (fpt z ψ) ⊆ C
  · rw [(he p z F ψ).2 hr]
    rcases h01 with h | h
    · exact absurd h (hsp.2 hr)
    · rw [h, sub_self]
  · rw [(he p z F ψ).1 hr]
    rcases h01 with h | h
    · rw [h, sub_self]
    · exact absurd (hsp.1 (by rw [h]; exact one_ne_zero)) hr
end GlobalTheory.CompanionTheory.Ar.Br.CvRule
