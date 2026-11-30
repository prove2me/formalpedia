-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig.tanV_comp_jetMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:41:07.716129+00:00
-- url     : https://prove2.me/submissions/01f60e2b-1771-4c9e-9f27-33e94adccd9d

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_ef.hex_a3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegreeOneStatement
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Theorems.hex_e8.hex_96.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_tanV_mk
import Theorems.hex_2e.hex_6a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_aeval_tan
import Theorems.hex_89.hex_c1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_const_of_mem_orig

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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {S : Type} [CommRing S] {κ : Type}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
theorem _root_.solution {κ' : Type} [Fintype κ'] [DecidableEq κ'] (φ : κ → MvPolynomial κ' S)
    (hφ : ∀ i, φ i ∈ orig S κ') (v : κ' → S) :
    (tanV v).comp (jetMap φ hφ : Jet S κ (0 + 1) →ₐ[S] Jet S κ' (0 + 1)) =
      tanV (fun i => ∑ j, MvPolynomial.coeff (Finsupp.single j 1) (φ i) * v j) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  show tanV v ((jetMap φ hφ : Jet S κ (0 + 1) →ₐ[S] Jet S κ' (0 + 1)) (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
    tanV _ (Ideal.Quotient.mk _ (MvPolynomial.X i))
  have e : (jetMap φ hφ : Jet S κ (0 + 1) →ₐ[S] Jet S κ' (0 + 1)) (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (φ i) := by
    show Ideal.Quotient.mk _ (MvPolynomial.aeval φ (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  rw [e, tanV_mk, tanV_mk, aeval_tan, MvPolynomial.aeval_X, const_of_mem_orig (hφ i), map_zero, zero_add]
end Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
