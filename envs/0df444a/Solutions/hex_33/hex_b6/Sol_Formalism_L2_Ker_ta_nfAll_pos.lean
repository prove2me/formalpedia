-- Prove2me | solution 1 for Formalism.L2.Ker.ta_nfAll_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:48:53.315286+00:00
-- url     : https://prove2.me/submissions/ddb8dbc1-91c1-4419-af00-4429f5a709eb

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
import Theorems.hex_c9.hex_65.Thm_Formalism_L2_Ker_lm_extremal_ne
import Theorems.hex_34.hex_aa.Thm_Formalism_L2_Ker_nm_fockF_self
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos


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
variable {ι : Type} [Fintype ι]
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} (l : ι → Formalism.BasicNotions.DomWeight n) (x : MvPolynomial (ι × Fin n × Fin n) ℂ) (hx : x ≠ 0) :
    0 < (nfAll l x x).re := by
  unfold nfAll
  have e : ∏ τ, Formalism.REAL.fockF (Formalism.BasicNotions.extremal ℂ n (l τ)) (Formalism.BasicNotions.extremal ℂ n (l τ)) =
      ((∏ τ, (Formalism.REAL.fockF (Formalism.BasicNotions.extremal ℂ n (l τ)) (Formalism.BasicNotions.extremal ℂ n (l τ))).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun τ _ => nm_fockF_self _
  rw [nm_fockF_self x, e, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos (Formalism.GradedWeylDivisibility.fockPos _ x hx).1 (Finset.prod_pos fun τ _ => (Formalism.GradedWeylDivisibility.fockPos _ _ (lm_extremal_ne (l τ))).1)
end Formalism.L2.Ker
