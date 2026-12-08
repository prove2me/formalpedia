-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.ActionDeriv.isOpen_and_fderiv_moebI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:06.955484+00:00
-- url     : https://prove2.me/submissions/e0b098b0-b2a0-4bd8-b8fe-93b1bfd3e804

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Theorems.hex_32.hex_4c.Thm_GlobalTheory_HodgeDomain_ActionDeriv_isOpen_domFlat
import Theorems.hex_d2.hex_c9.Thm_GlobalTheory_HodgeDomain_ActionDeriv_diffOn_moebI
import Theorems.hex_13.hex_b1.Thm_GlobalTheory_HodgeDomain_ActionDeriv_fderiv_moebI
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.HodgeDomain.ActionDeriv
variable {ι : Type} [Fintype ι] {p q : ℕ}
namespace GlobalTheory.HodgeDomain.ActionDeriv
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (p q : ℕ), IsOpen (DomFlat ι p q) ∧ ∀ g ∈ UpqI ι p q, DifferentiableOn ℂ (fun v => flat (moebI g (unflat v))) (DomFlat ι p q) ∧ ∀ z ∈ DomI ι p q, ∀ ξ : Pt ι p q, fderiv ℂ (fun v => flat (moebI g (unflat v))) (flat z) (flat ξ) = flat (fun τ => tanAct (g τ) (z τ) (ξ τ)) :=
  fun _ _ _ _ => ⟨isOpen_domFlat, fun _ hg => ⟨diffOn_moebI hg, fun _ hz ξ => fderiv_moebI hg hz ξ⟩⟩
end GlobalTheory.HodgeDomain.ActionDeriv
