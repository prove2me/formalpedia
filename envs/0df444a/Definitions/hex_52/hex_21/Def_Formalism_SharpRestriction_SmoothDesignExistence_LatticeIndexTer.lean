-- Prove2me | Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:06:12.438227+00:00
-- url     : https://prove2.me/theorems/5221488a-42b5-5c8e-9ff1-222e1765a675
-- title:
--   Lattice Index Ter
-- statement:
--   Definitions and structural lemmas for Lattice Index Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LatticeIndexTer.lean

import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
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
open Formalism.BasicNotions Formalism.BasicNotions.DV
section Family
variable {eps : ℝ} (Fm : FamP eps)
def LevelPrimeItems (crystallineComparison : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), product_first_zeroth_parts.HidaSetting (Fm.D x i) u →
    product_first_zeroth_parts.Conclusion2 (Fm.D x i) u ∧ product_first_zeroth_parts.Conclusion5 (Fm.D x i) u crystallineComparison ∧ product_first_zeroth_parts.Conclusion6 (Fm.D x i) u ∧ product_first_zeroth_parts.Conclusion5Sharp (Fm.D x i) u
structure ExtC (C3 crystallineComparison : ℝ) : Prop where

  linkG : LinkG Fm

  g69 : AuxBlock8.ConclusionOnFamily Fm Fm.GK Fm.Gx
  localLemmaThreeThreeTwo : CornerGLContinuity.FamilyOrdersLargePrimeBoundConstant Fm
  g32 : CornerGLContinuity.FamilyBadPrimeBound Fm
  gTauSz : CornerGLContinuity.FamilyCutSizes Fm
  gTa : CornerGLContinuity.FamilyWeightSumBound Fm
  n33 : ArithmeticCylinders.FamilyExpDeficitBound' Fm

  gl23 : flipTwoThree.ConclusionF5 Fm ∧ flipTwoThree.ConclusionF6 Fm

  gl24 : StandardLattice.FamilyPartFour Fm C3 ∧ StandardLattice.PartFiveFamilyBounds Fm

  gl10 : LevelPrimeItems Fm crystallineComparison
  nuFull : NuFullF Fm

  n56 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ∃ (HW : HWOf (Fm.D x i).loc)
    (F : FonOf (Fm.D x i).loc (Fm.D x i).locA HW) (Cm : CmpOf (Fm.D x i).loc (Fm.D x i).locA HW F),
    DeltaInvariantLattices.aux₃ (Fm.D x i) HW F Cm ∧ DeltaInvariantLattices.ConclusionE (Fm.D x i) HW F
structure BrC : Prop where

  colVal : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u)
  br25 : ∃ C0 : ℝ, ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, J.RankHyp (Fm.D x i) ∧
    ∃ Δ : ℝ, StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ (fun j ρ => wSz (Fm.D x i) (j + 1) ρ)
variable {Fm}
end Family
end Formalism.MainNotions.Pk
end


