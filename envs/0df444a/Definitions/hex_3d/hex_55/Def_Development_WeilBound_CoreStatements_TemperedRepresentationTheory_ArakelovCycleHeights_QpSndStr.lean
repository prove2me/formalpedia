-- Prove2me | Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:34:51.481635+00:00
-- url     : https://prove2.me/theorems/3d551f6c-5df3-5122-a4a9-5821eacd5981
-- title:
--   Qp Snd Str
-- statement:
--   Definitions and structural lemmas for Qp Snd Str, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/QpSndStr.lean

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
import Definitions.hex_1d.hex_23.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExtLBAmb
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
namespace GlobalTheory.ArithmeticHeightTower
def twB (m : ℕ) (n : Fin (m + 1) → ℕ) (c : Fin m) (t : ℤ) : LB (MP ℤ m n) :=
  tw ((O1 ℤ (n c.succ)).pull (pr ℤ m n c.succ)) ((O1 ℤ (n 0)).pull (pr ℤ m n 0)) t
def IsTwB {m : ℕ} {n : Fin (m + 1) → ℕ} (M : HermLB (mpStr ℤ m n)) : Prop :=
  ∃ (c : Fin m) (t : ℤ), Nonempty (LBIso M.B (twB m n c t))
abbrev QP (n' m : ℕ) (n : Fin (m + 1) → ℕ) : Scheme.{0} := pullback (toSpecBase ℤ n') (mpStr ℤ m n)
abbrev qpStr (n' m : ℕ) (n : Fin (m + 1) → ℕ) : QP n' m n ⟶ Sp ℤ := pullback.fst _ _ ≫ toSpecBase ℤ n'
abbrev qpSnd (n' m : ℕ) (n : Fin (m + 1) → ℕ) : QP n' m n ⟶ MP ℤ m n := pullback.snd _ _
theorem qpSnd_str (n' m : ℕ) (n : Fin (m + 1) → ℕ) : qpSnd n' m n ≫ mpStr ℤ m n = qpStr n' m n :=
  pullback.condition.symm
def HeightsZ : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)), IsTwB M → ∃ h, M.IsArithHeight h
def HeightsQ : Prop := ∀ (n' m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)), IsTwB M →
  ∃ h, (M.pull (qpSnd n' m n) (qpSnd_str n' m n)).IsArithHeight h
def FormZ : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ MP ℤ m n)
  [IsClosedImmersion i] (D : ℕ), IsArithVar (i ≫ mpStr ℤ m n) D → ∀ (ι : Type) [Fintype ι] (M : ι → HermLB (mpStr ℤ m n)),
    (∀ j, IsTwB (M j)) → ∃ Φ, IsArFun (fun j => (M j).restr i) D Φ
def MixZ : Prop := ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
  (i : X ⟶ MP ℤ m n) [IsClosedImmersion i] (D : ℕ), IsArithVar (i ≫ mpStr ℤ m n) D →
    ∀ (ι : Type) [Fintype ι] (M₀ : HermLB (mpStr ℤ m n)) (M : ι → HermLB (mpStr ℤ m n)), IsTwB M₀ → (∀ j, IsTwB (M j)) →
      GlobalTheory.Published.Amb.MixOn (i ≫ mpStr ℤ m n) D ι (M₀.restr i) (fun j => (M j).restr i)
def ProjQ : Prop := ∀ (n' m : ℕ) (n : Fin (m + 1) → ℕ) (Y : Scheme.{0}) [IsIntegral Y] (j : Y ⟶ QP n' m n)
  [IsClosedImmersion j] (e : ℕ), IsArithVar (j ≫ qpStr n' m n) e →
    topologicalKrullDim (closure ({qpSnd n' m n (j (genericPoint Y))} : Set (MP ℤ m n))) = (e + 1 : ℕ) →
    (qpSnd n' m n).residueDegree (j (genericPoint Y)) ≠ 0 → ∀ (M : HermLB (mpStr ℤ m n)), IsTwB M →
    ∀ (h : MP ℤ m n → ℝ) (h' : QP n' m n → ℝ), M.IsArithHeight h →
      (M.pull (qpSnd n' m n) (qpSnd_str n' m n)).IsArithHeight h' →
        h' (j (genericPoint Y)) = ((qpSnd n' m n).residueDegree (j (genericPoint Y)) : ℝ) *
          h (qpSnd n' m n (j (genericPoint Y)))
def CyclesZ : Prop := HeightsZ ∧ HeightsQ ∧ FormZ ∧ MixZ ∧ ProjQ
end GlobalTheory.ArithmeticHeightTower


