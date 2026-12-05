-- Prove2me | solution 1 for GlobalTheory.LevRead.read_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:32.885069+00:00
-- url     : https://prove2.me/submissions/dc2d66f7-a472-4659-acfe-090e5c10c6b3

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_LevRead_evR_pull_genScal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevRead
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
theorem solution (d : DeltaDat Xo c 0) (σ₂ : d.c₂.F →+* ℂ) (U : Unf Xo c (σ₂.comp (d.eF : c.F →+* d.c₂.F)) r)
    (U₂ : Unf d.Xo₂ d.c₂ σ₂ r) (k₂ : U₂.Comp) (k : U.Comp) (δ : GL (Fin r) E)
    (hOver : GlobalTheory.LevModel.Over d σ₂ U U₂ k₂ k δ) (x : Frame (U₂.X k₂).Ψ r) (hx : x ∈ (U₂.X k₂).dom)
    (x' : Frame (U.X k).Ψ r) (hm : GlobalTheory.LevModel.Moved (U₂.X k₂) (U.X k) δ x x') :
    ∃ t : ℂ, ((∀ τ i, ‖dmin (U₂.X k₂).Gm x τ i‖ = 1) → ‖t‖ = 1) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, ∀ g : Rul d.Xo₂ d.c₂, Pull d f g →
        rdU U₂ g k₂ x = t ^ n * rdU U f k x' := by
  obtain ⟨hx', t, hmod, hy⟩ := hOver x hx x' hm
  letI a₁ : Algebra c.F (CAt σ₂) := (σ₂.comp (d.eF : c.F →+* d.c₂.F)).toAlgebra
  obtain ⟨y, hb, hov⟩ := hy
  refine ⟨t, hmod, fun a n f hf g hP => ?_⟩
  have r2 : rdU U₂ g k₂ x = toC (evR d.Xo₂ d.c₂ g (U₂.un k₂ ⟨x, hx⟩)) := dif_pos hx
  have r1 : rdU U f k x' = toC (evR Xo c f (U.un k ⟨x', hx'⟩)) := dif_pos hx'
  rw [r2, r1]
  exact @evR_pull_genScal E _ _ _ H Dw l Xo c ℂ _ _ a₁ d (inferInstanceAs (Algebra d.c₂.F (CAt σ₂))) (fun _ => rfl)
    a n f hf g hP t _ _ _ hb hov
