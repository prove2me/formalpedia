-- Prove2me | Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:01.331726+00:00
-- url     : https://prove2.me/theorems/5177c9c0-711a-5198-9faa-e10f35b0ad55
-- title:
--   Link GLOBALPk
-- statement:
--   Definitions and structural lemmas for Link GLOBALPk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LinkGLOBALPk.lean

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory
structure FamGL (𝒞 : FamClass) (C0 eL C3 crystallineComparison C22 : ℝ) : Prop where
  s59 : Closed 𝒞 fun Fm _ => ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i)
  s22 : Closed 𝒞 fun Fm _ => TaylorLogMetric.StatementFamilyConstant Fm C22
  s23 : Closed 𝒞 fun Fm _ => flipTwoThree.KudlaFamilyStatement Fm
  s24 : Closed 𝒞 fun Fm _ => StandardLattice.KudlaFamilyStatement Fm C3
  s10 : Closed 𝒞 fun Fm _ => product_first_zeroth_parts.KudlaFamilyStatement Fm crystallineComparison
  provedFourF : Closed 𝒞 fun Fm _ => LocalQuadraticParts.SlopeLemmaFamily Fm
  provedFiveF : Closed 𝒞 fun Fm _ => LocalQuadraticParts.SlopeLossFamily Fm eL
  hF3 : Closed 𝒞 fun Fm _ => StandardLattice.FamilyTheoremThreeAdmitted Fm
  tVol : Closed 𝒞 fun Fm _ => StandardLattice.TiesF Fm
  tOm : Closed 𝒞 fun Fm _ => ∀ x (i : Fm.Ix x), ∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ)
  tFree : Closed 𝒞 fun Fm _ => ∀ x (i : Fm.Ix x), ThFree (Fm.D x i)
  tTh : Closed 𝒞 fun Fm _ => ∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C22
  t7 : Closed 𝒞 fun Fm _ => flipTwoThree.admF7 Fm
  tCV : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u)
  t10 : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u
end Formalism.MainNotions.Pk
end


