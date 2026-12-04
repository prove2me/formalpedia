-- Prove2me | solution 1 for Formalism.L2.Ker.lowerTieAt_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:49.160127+00:00
-- url     : https://prove2.me/submissions/306b5d8d-e125-4c9d-bc2e-8ec0358ac7b9

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_70.hex_ae.Thm_Formalism_L2_Ker_lowerTieAt_pos
import Theorems.hex_dc.hex_e0.Thm_Formalism_L2_Ker_lowerTieAt_other
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}
  {coM : D.what₂.places.Pl → (D.fm u).clsP → (((D.mem u).C.Y D.R.m → ℂ) →ₗ[ℂ]
    MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)}
  {gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ}
namespace Formalism.L2.Ker
theorem _root_.solution (h : LowerTieAt D u coM gP) (w : D.what₂.places.Pl) (c : (D.fm u).clsP) (hS : SeenAt D u coM w c) (t : ℂ)
    (coP' : (D.mem u).P.Wrow →ₗ[ℂ] ((D.fm u).clsP → MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m - 1) × Fin (D.R.N D.R.m - 1)) ℂ))
    (h1 : ∀ φ ∈ (D.fm u).Fi D.R.m, ∀ c, coP' (t • Pt D u φ) c = brTen D u (coM w c (φ ((D.fm u).til c))))
    (h3 : ∀ z ∈ (D.fm u).ptC, ((D.fm u).ipP z z).re = ∑ c, ((Nat.card ((D.fm u).stabilizer₂ c) : ℝ))⁻¹ *
      (nfAll (D.fm u).sg (blk (fun τ => Formalism.BasicNotions.sqAct ℂ _ (sgTr D u τ) (gP w c τ)) (coP' z c))
        (blk (fun τ => Formalism.BasicNotions.sqAct ℂ _ (sgTr D u τ) (gP w c τ)) (coP' z c))).re) : ‖t‖ = 1 := by
  obtain ⟨φ, hφ, hpos⟩ := lowerTieAt_pos h w c hS
  have h4 := lowerTieAt_other h w φ hφ coP' h3 (t • Pt D u φ) ((D.fm u).ptC.smul_mem t (h.1 φ hφ)) (h1 φ hφ)
  rw [((D.fm u).ipP (t • Pt D u φ)).map_smul t (Pt D u φ), (D.fm u).ipP.map_smulₛₗ t (Pt D u φ), LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul] at h4
  have h5 : ‖t‖ ^ 2 = 1 := by
    have : (‖t‖ ^ 2 - 1) * ((D.fm u).ipP (Pt D u φ) (Pt D u φ)).re = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpos.ne'
  have h6 : 0 ≤ ‖t‖ := norm_nonneg _
  nlinarith
end Formalism.L2.Ker
