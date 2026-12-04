-- Prove2me | Definitions.hex_e2.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T04:21:08.499477+00:00
-- url     : https://prove2.me/theorems/e222f0f4-44ab-5d09-a86b-ae0b9f85708f
-- title:
--   Partner Count Of Steps
-- statement:
--   Definitions and structural lemmas for Partner Count Of Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountOfSteps.lean

import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lead
variable {K : Type*} [CommRing K]
def leadM {m : ℕ} (X : Matrix (Fin m) (Fin m) K) (l : ℕ) : K :=
  if hl : l ≤ m then (X.submatrix (Fin.castLE hl) (Fin.castLE hl)).det else 0
end Lead
section Mats
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Loc.Model F E)
def mkMat {m : ℕ} (P : Matrix (Fin m) (Fin m) E) (hP : ∀ a b, P a b ∈ M.R) (hu : IsUnit P.det) : M.Mat m :=
  ⟨Matrix.of fun a b => ⟨P a b, hP a b⟩, by
    have : (Matrix.of fun a b => (⟨P a b, hP a b⟩ : M.R)).map M.R.subtype = P := rfl
    rw [this]; exact hu⟩
def headMat {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) E) (hP : ∀ a b, P a b ∈ M.R)
    (hu : IsUnit (leadM P m)) : M.Mat m :=
  ⟨Matrix.of fun a b => ⟨P a.castSucc b.castSucc, hP _ _⟩, by
    have e1 : (Matrix.of fun a b => (⟨P a.castSucc b.castSucc, hP _ _⟩ : M.R)).map M.R.subtype =
        P.submatrix (Fin.castLE (Nat.le_succ m)) (Fin.castLE (Nat.le_succ m)) := by
      ext a b; rfl
    have e2 : leadM P m = (P.submatrix (Fin.castLE (Nat.le_succ m)) (Fin.castLE (Nat.le_succ m))).det := by
      unfold leadM; exact dif_pos _
    rw [e1, ← e2]; exact hu⟩
end Mats
section Cut
def BridgeBA : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E) (m : ℕ) (n s : E) (P₁ P₂ X₁ X₂ L₁ U₁ L₂ U₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) E),
    IsLo L₁ → IsUp U₁ → IsLo L₂ → IsUp U₂ → P₁ = L₁ * X₁ * U₁ → P₂ = L₂ * X₂ * U₂ →
    (∀ a : Fin m, X₁ a.castSucc (Fin.last m) = 0 ∧ X₁ (Fin.last m) a.castSucc = 0 ∧
      X₂ a.castSucc (Fin.last m) = 0 ∧ X₂ (Fin.last m) a.castSucc = 0) →
    X₁ (Fin.last m) (Fin.last m) = s → X₂ (Fin.last m) (Fin.last m) = s → IsUnit (s + n) → n ∈ M.R →
    ∀ (Y₁ Y₂ : M.Mat m) (be₁ be₂ al₁ al₂ : Fin m → M.R),
      (∀ a b : Fin m, (Y₁.Z a b : E) = P₁ a.castSucc b.castSucc ∧ (Y₂.Z a b : E) = P₂ a.castSucc b.castSucc) →
      (∀ a : Fin m, (be₁ a : E) = P₁ a.castSucc (Fin.last m) ∧ (be₂ a : E) = P₂ a.castSucc (Fin.last m) ∧
        (al₁ a : E) = P₁ (Fin.last m) a.castSucc ∧ (al₂ a : E) = P₂ (Fin.last m) a.castSucc) →
      (∀ a b, P₁ a b ∈ M.R) → (∀ a b, P₂ a b ∈ M.R) →
      ∃ Z₁ Z₂ : M.Mat (m + 1), Z₁.Z.map M.R.subtype = P₁ + n • Ecorner m ∧
        Z₂.Z.map M.R.subtype = P₂ + n • Ecorner m ∧ M.nIsoBA Y₁ Y₂ be₁ be₂ al₁ al₂ = M.nIso Z₁ Z₂
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
def LeadZZ : Prop :=
  ∀ (p : PlF D) (Zh : MatP D p) (T T' : (D.s.atP p).Fp),
    (leadM Zh D.R.rS = 0 ↔ leadM (Loc.HermSp.ZZplusOf (Zd.M p) Zh T T') D.R.rS = 0) ∧
    (IsUnit (leadM Zh D.R.rS) ↔ IsUnit (leadM (Loc.HermSp.ZZplusOf (Zd.M p) Zh T T') D.R.rS)) ∧
    (leadM Zh D.R.rS = 0 → IsUnit (leadM Zh (D.R.rS + 1)) →
      IsUnit (Loc.HermSp.ZZplusOf (Zd.M p) Zh T T').det)
def ModKind : Prop :=
  ∀ (p : PlF D) (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)),
    (Dmin w D.R.rS = 0 → leadM (modMat Zd.δ T T' p w) D.R.rS = 0) ∧
    (Dmin w D.R.rS ≠ 0 → IsUnit (leadM (modMat Zd.δ T T' p w) D.R.rS) ∧
      (∀ a : Fin D.R.rS, modMat Zd.δ T T' p w a.castSucc (Fin.last D.R.rS) = 0 ∧
        modMat Zd.δ T T' p w (Fin.last D.R.rS) a.castSucc = 0) ∧
      modMat Zd.δ T T' p w (Fin.last D.R.rS) (Fin.last D.R.rS) =
        blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w) ∧
      IsUnit (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w) +
        ((nSh (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w)) : ℕ) : (D.s.atP p).Ep)))
end Cut
end Formalism.L2.SG.Pf.PCount


