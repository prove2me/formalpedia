-- Prove2me | solution 1 for GlobalTheory.FrameCompare.jetSubstP_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:04.431231+00:00
-- url     : https://prove2.me/submissions/3c6ddbaf-0f0c-48f1-91f5-c5c5284c16d3

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {S : Type} [CommRing S] {d : ℕ}
attribute [local semireducible] castGen

namespace GlobalTheory.FrameCompare
theorem _root_.solution {κ κ' : Type} (m : ℕ) {φ ψ : κ → MvPolynomial κ' S}
    (h : ∀ s, (Ideal.Quotient.mk _ (φ s) : Jet S κ' m) = Ideal.Quotient.mk _ (ψ s)) : jetSubstP m φ = jetSubstP m ψ :=
  jet_hom_ext fun s => by
    have aug : ∀ P : MvPolynomial κ' S, (jetAug : Jet S κ' m →ₐ[S] S) (Ideal.Quotient.mk _ P) =
        MvPolynomial.constantCoeff P := fun P => by
      show MvPolynomial.aeval (fun _ => (0 : S)) P = _
      rw [MvPolynomial.aeval_zero']; rfl
    have hc : MvPolynomial.constantCoeff (φ s) = MvPolynomial.constantCoeff (ψ s) := by rw [← aug, ← aug, h]
    rw [jetSubstP, jetSubstP, jetMap_mk, jetMap_mk, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_sub, map_sub, h, hc]
end GlobalTheory.FrameCompare
