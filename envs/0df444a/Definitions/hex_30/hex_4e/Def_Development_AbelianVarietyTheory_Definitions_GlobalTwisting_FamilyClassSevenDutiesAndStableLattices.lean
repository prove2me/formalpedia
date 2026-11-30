-- Prove2me | Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:17:56.673149+00:00
-- url     : https://prove2.me/theorems/304e568d-d8ba-595a-b9af-c216ed9e09c5
-- title:
--   Family Class Seven Duties And Stable Lattices
-- statement:
--   Definitions and structural lemmas for Family Class Seven Duties And Stable Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/FamilyClassSevenDutiesAndStableLattices.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EX.DQ
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
def TupUsedAt (D : D7) : Prop := ∀ μ : D.what₂.Tup, DV.Used D μ
def GoodAllAt (D : D7) (C : NChoice D) (I : TwIn D) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → I.Ok (C.twI w) ∧
    ∀ a : ℤ, Nat.Coprime a.natAbs (D.ntw.l (C.twI w)) → TwGoodOne D I (C.twI w) (C.sd w) (C.Q w) (C.k' w) (C.psi' w ^ a)
def TwAllAt (D : D7) (C : NChoice D) (T : ThData D) : Prop :=
  TwConjAt D C ∧ ∃ (N0 : D.ntw.Tw → ℕ) (S : ∀ (i' : D.ntw.Tw) (j : ℕ) (b : Bool), Finset (D.nexp.Dat i' j b)),
    GoodAllAt D C ⟨twEOf T, N0, S⟩
def MtStableAt (D : D7) : Prop :=
  ∀ (μ : D.what₂.Tup) (a : 𝓞 D.what₂.LL), ∀ y ∈ (D.what₂.Mtilde μ).carrier,
    D.what₂.embLL (a : D.what₂.LL) • y ∈ (D.what₂.Mtilde μ).carrier
def QD (D : D7) (O : Obj D) : Prop := TupUsedAt D ∧ TwAllAt D O.nch O.xd ∧ MtStableAt D
def withQD (QO : ∀ D : D7, Obj D → Prop) : ∀ D : D7, Obj D → Prop := fun D O => QO D O ∧ QD D O
def TupUsedF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x (_ : Fm.x1 < x), x0 ≤ x → ∀ (i : Fm.Ix x), ∀ μ : (Fm.D x i).what₂.Tup, DV.Used (Fm.D x i) μ
def TwAllF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    TwConjAt (Fm.D x i) (Fm.ex x hx i).nch ∧
      ∃ (N0 : (Fm.D x i).ntw.Tw → ℕ) (S : ∀ (i' : (Fm.D x i).ntw.Tw) (j : ℕ) (b : Bool), Finset ((Fm.D x i).nexp.Dat i' j b)),
        GoodAllAt (Fm.D x i) (Fm.ex x hx i).nch ⟨twE Fm x hx i, N0, S⟩
def MtStableF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (μ : (Fm.D x i).what₂.Tup) (a : 𝓞 (Fm.D x i).what₂.LL),
    ∀ y ∈ ((Fm.D x i).what₂.Mtilde μ).carrier,
      (Fm.D x i).what₂.embLL (a : (Fm.D x i).what₂.LL) • y ∈ ((Fm.D x i).what₂.Mtilde μ).carrier
def Duty7 {eps : ℝ} (Fm : FamP eps) : Prop :=
  DC.PageFix Fm ∧ DC.PageWin Fm ∧ DC.globalTwisting_fact Fm ∧ DC.TameDistinctF Fm ∧ DC.WallAll Fm ∧ TupUsedF Fm ∧ TwAllF Fm
def cls7 (QO : ∀ D : D7, Obj D → Prop) : FamClass := DC.cls (ptO (withQD QO))
end GlobalTheory.EX.DQ
end


