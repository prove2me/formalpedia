-- Prove2me | Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:20.216202+00:00
-- url     : https://prove2.me/theorems/3e0d854d-eb4b-53d6-8895-afbcde11968d
-- title:
--   Abs Pointwise Mono Constant
-- statement:
--   Definitions and structural lemmas for Abs Pointwise Mono Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/AbsPointwiseMonoConstant.lean

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
end Formalism.MainNotions.BridgeLemma
end
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
section Loss
variable {k r : ℕ} (b : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (p : Point ℂ (r + 1))
end Loss
end Formalism.MainNotions.BridgeLemma
end
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
end Formalism.MainNotions.BridgeLemma
end
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory Finset
open scoped ENNReal InnerProductSpace
def triangularNumber (j : ℕ) : ℕ := ∑ i ∈ range j, (i + 1)
def superfactorial (j : ℕ) : ℝ := ∏ i ∈ range j, (i.factorial : ℝ)
def CellWeightBound (D : D7) : Prop :=
  ∀ (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)),
    inWb D.R.k D.R.rS z → inWb D.R.k D.R.rS z' → 0 < Tz D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z' →
    RelPt D z z' γ p →
    0 < ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS z) (Tz D.R.k D.R.rS z') p ∧
    Gf D.R.k D.R.rS z z' γ ^ D.R.k ≤ ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS z) (Tz D.R.k D.R.rS z') p *
      (max (Gf D.R.k D.R.rS z z' γ) (Gf D.R.k D.R.rS z z' γ)⁻¹ *
        ((ptBlockEnds p).map fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (2 * (D.R.m + 4))).prod)
def blockEndsFrom : ℕ → List (ℂ × ℕ) → List ℕ
  | _, [] => []
  | a, (_, s) :: bs => (a + s) :: blockEndsFrom (a + s) bs
def MinorModuliChain (δ : ℕ → ℝ) : ℕ → List (ℂ × ℕ) → Prop
  | _, [] => True
  | a, (t, s) :: bs => δ (a + s) = δ a * ‖t‖ ^ s ∧ MinorModuliChain δ (a + s) bs
def L2WithSizeDecay (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch : ℝ) : Prop :=
  UnitaryVolumeMass.ForAmpH D large₂ C' Cl Cg cb Cu cT CT C0 A C1 fun τ w w' W S γ p νR =>
    ∀ q : ℕ, (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2 →
      normalizedLocalScale D w * Gf D.R.k D.R.rS W.z W.z' γ ^ D.R.k * hsNormSq (S.J νR γ) / Module.finrank ℂ W.Wp ≤
        lossV large₂.sc.b C D.R.m W.z W.z' γ p * (tvPr D τ w' ^ D.R.k)⁻¹ *
          sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)))
def HilbertSchmidtBoundWithSizeDecay (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch : ℝ) : Prop :=
  UnitaryVolumeMass.ForAmpH D large₂ C' Cl Cg cb Cu cT CT C0 A C1 fun τ w w' W S γ p νR =>
    ∀ q : ℕ, (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2 →
    normalizedLocalScale D w * Gf D.R.k D.R.rS W.z W.z' γ ^ D.R.k * hsNormSq (S.J νR γ) / Module.finrank ℂ W.Wp ≤
      lossV large₂.sc.b C D.R.m W.z W.z' γ p * (tvPr D τ w' ^ D.R.k)⁻¹ *
        sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ ^ (-(2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)))
def AbsWithSizeDecay (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch : ℝ) : Prop :=
  UnitaryVolumeMass.ForAmpH D large₂ C' Cl Cg cb Cu cT CT C0 A C1 fun _ _ _ W S γ p νR =>
    ∀ q : ℕ, (q : ℝ) ≤ Cpr * D.R.k * (D.R.m : ℝ) ^ 2 →
    DminN W.z W.z' γ D.R.rS ≠ 0 →
      ‖S.J νR γ‖ ≤ lossP large₂.sc.b C D.R.m W.z W.z' γ p *
        (C / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) *
        (‖DminN W.z W.z' γ D.R.rS‖ ^ (D.R.k - 2 - D.R.rS))⁻¹ *
        sizeV (scalePowQuadraticExponent D large₂ Ch) W.z W.z' γ ^ (-((q : ℝ) / ((D.R.rS : ℝ) + 1)))
def AbsAllParameters (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A C1 Cn C : ℝ) : Prop :=
  ∀ τ w w', HypTT D w w' → ∀ θ, normWin D large₂ C1 θ → ∀ W, GoodW D τ w w' θ W →
    ∀ lam', l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → ∀ S : LocS W, GoodS D lam' S →
      ∀ γ p, RelPt D W.z W.z' γ p → ∀ θ', normWin D large₂ C1 θ' → ∀ νR, RMeas D W γ θ' νR →
        Hyp D large₂ w w' C' Cl Cg cb Cu cT CT C0 A → DminN W.z W.z' γ D.R.rS ≠ 0 →
          ‖S.J νR γ‖ ≤ lossP large₂.sc.b C D.R.m W.z W.z' γ p *
            (C / (D.R.k * D.host.v)) ^ (D.R.rS * (D.R.k - 2 - D.R.rS)) *
            (‖DminN W.z W.z' γ D.R.rS‖ ^ (D.R.k - 2 - D.R.rS))⁻¹
def DegreeRatioUnitShiftBound (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 hilbertNinetyConstant : ℝ) : Prop :=
  Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 →
  ∀ τ w w', HypTT D w w' → ∀ θ, normWin D large₂ C1 θ → ∀ W, GoodW D τ w w' θ W →
    ∀ lam', l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → ∀ A : LocS W, GoodS D lam' A →
      ∀ (I : Finset (Fin (2 * D.R.rS + D.R.k + 1))) (s : ℝ), (s = 1 ∨ s = -1) →
        ∀ A' : LocS W, GoodS D (lam' + s • epsI I) A' → A'.deg / A.deg ≤ (D.R.r : ℝ) ^ (hilbertNinetyConstant * (I.card : ℝ))
section Fam
variable {eps : ℝ} (Fm : FamP eps)
def FamilyAbsWithConvergence (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  ∃ Ca : ℝ, 0 ≤ Ca ∧ OwnEv Fm fun C' Cl x i =>
    VanishingOnXAndXPlusBranching.Conclusion4 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Ca ∧
      VanishingOnXAndXPlusBranching.PrimeSumLogBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1
def FamilyDecayBound (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  ∃ Cd Ch : ℝ, 0 ≤ Ch ∧ ∀ Cpr : ℝ, ∀ C ≥ Cd, ∀ δ > 0, OwnEv Fm fun C' Cl x i =>
    VanishingOnXAndXPlusBranching.division_rows_rational_lattice (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch δ
def FamilyAbsFromMoments (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  VanishingOnXAndXPlusBranching.admF3 Fm Cg cb Cu cT CT C0 C1 → VanishingOnXAndXPlusBranching.adm6 → VanishingOnXAndXPlusBranching.adm7 → FamilyAbsWithConvergence Fm Cg cb Cu cT CT C0 A C1
def FamilyDecayFromAbs (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  VanishingOnXAndXPlusBranching.AdmFAt Fm Cg cb Cu cT CT C0 C1 → FamilyAbsWithConvergence Fm Cg cb Cu cT CT C0 A C1 → FamilyDecayBound Fm Cg cb Cu cT CT C0 A C1
def FamilyAbsWithDecay (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  ∃ Ca Ch : ℝ, 0 ≤ Ca ∧ 0 ≤ Ch ∧ ∀ Cpr : ℝ, OwnEv Fm fun C' Cl x i =>
    AbsWithSizeDecay (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cpr Ca Ch
def FamilyL2WithDecay (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  ∃ K Kh : ℝ, ∀ Cpr : ℝ, ∀ C ≥ K, ∀ Ch ≥ Kh, OwnEv Fm fun C' Cl x i =>
    HilbertSchmidtBoundWithSizeDecay (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch
def FamilyDegreeRatioUnitShiftBound (Cg cb Cu cT CT C0 C1 : ℝ) : Prop :=
  ∃ hilbertNinetyConstant : ℝ, 0 ≤ hilbertNinetyConstant ∧ ∀ Cn : ℝ, OwnEv Fm fun C' Cl x i =>
    DegreeRatioUnitShiftBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 hilbertNinetyConstant
def FamilyAbsAllParameters (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ Cn : ℝ, OwnEv Fm fun C' Cl x i =>
    AbsAllParameters (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cn Ca
def FamilyAbsAllAndConvergenceOfHypotheses (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  VanishingOnXAndXPlusBranching.AdmFAt Fm Cg cb Cu cT CT C0 C1 →
    FamilyAbsAllParameters Fm Cg cb Cu cT CT C0 A C1 ∧
      OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.PrimeSumLogBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1
def FamilyAbsDecayAndConvergenceOfHypotheses (Cg cb Cu cT CT C0 A C1 : ℝ) : Prop :=
  VanishingOnXAndXPlusBranching.AdmFAt Fm Cg cb Cu cT CT C0 C1 → FamilyAbsWithDecay Fm Cg cb Cu cT CT C0 A C1 ∧
    OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.PrimeSumLogBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1
end Fam
end Formalism.MainNotions.BridgeLemma
end


