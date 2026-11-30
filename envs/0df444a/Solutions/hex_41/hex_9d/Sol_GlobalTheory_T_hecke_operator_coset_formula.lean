-- Prove2me | solution 1 for GlobalTheory.T.hecke_operator_coset_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:58.282123+00:00
-- url     : https://prove2.me/submissions/204d4a34-5589-4ff7-b4b4-3c9f75c70a97

import Mathlib
import Definitions.hex_8c.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetFormula
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_56.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetFormulaStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_8b.hex_d1.Thm_GlobalTheory_CompanionTheory_HeckeAvg_heckeG_eq_average


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G), IsOpen (J : Set G) → IsCompact (J : Set G) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (g : G) (U : Module.End ℂ (fixed π J)), PositivityTheory.Lbc.IsHeckeOpG π J g U → ∀ (r : ℕ) (x : Fin r → G), 0 < r → (∀ i, x i ∈ J) → (∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ J ⊓ J.map (MulAut.conj g).toMonoidHom) → ∀ v : fixed π J, ((U v : fixed π J) : V) = ((r : ℂ)⁻¹) • ∑ i, π (x i * g) (v : V) := by
  first | exact @GlobalTheory.CompanionTheory.HeckeAvg.heckeG_eq_average | exact GlobalTheory.CompanionTheory.HeckeAvg.heckeG_eq_average | (intros; apply GlobalTheory.CompanionTheory.HeckeAvg.heckeG_eq_average <;> assumption)
end _root_.GlobalTheory.T
