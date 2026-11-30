-- Prove2me | Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:43:51.862846+00:00
-- url     : https://prove2.me/theorems/138f23fa-edc7-5a64-99b4-2f2f9ee86750
-- title:
--   Common
-- statement:
--   Definitions and structural lemmas for Common, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/Common.lean

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
section Alg
variable {R : Type} [CommRing R] {r : ℕ}
def headCols (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : Submodule R (Fin (r + 1) → R) :=
  Submodule.span R (Set.range fun a : Fin r => fun i => Z i a.castSucc)
abbrev MbMod (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : Type :=
  (Fin (r + 1) → R) ⧸ headCols Z
def bCls (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : MbMod Z :=
  Submodule.Quotient.mk (fun i => Z i (Fin.last r))
def eCl (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : MbMod Z :=
  Submodule.Quotient.mk (Pi.single (Fin.last r) 1)
def IsoMbe (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : Type :=
  {γ : MbMod Z₁ ≃ₗ[R] MbMod Z₂ // γ (bCls Z₁) = bCls Z₂ ∧ γ (eCl Z₁) = eCl Z₂}
end Alg
section Props
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def headDet (M : Model F E) {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) M.R) : E :=
  ((Z.map M.R.subtype).submatrix Fin.castSucc Fin.castSucc).det
def ThetaMbe0 (M : Model F E) (r n : ℕ) (mode : Bool) : Prop :=
  (M.split.isSome = mode) →
  ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V), Module.finrank E V = n →
  ∀ (t₁ : Term V M r) (f₂ f₂' : Fin (r + 1) → V)
    (φ : H.Wb t₁.f ≃ₗ[E] H.Wb f₂) (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂'), LocalCountHypotheses H t₁ f₂ f₂' φ φ' →
    H.Dl t₁.f t₁.f' r = 0 →
    ∀ (Z₁ Z₂ : M.Mat (r + 1)), Z₁.Z.map M.R.subtype = H.ZZplus t₁ →
      Z₂.Z.map M.R.subtype = HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T' →
      Nat.card (Theta H t₁ ⟨⊥, f₂, f₂', t₁.T, t₁.T'⟩ φ φ') = Nat.card (IsoMbe Z₁.Z Z₂.Z)
def Mbe0 (M : Model F E) (r : ℕ) : Prop :=
  ∀ Z₁ Z₂ : M.Mat (r + 1), headDet M Z₁.Z = 0 → headDet M Z₂.Z = 0 →
    Nat.card (IsoMbe Z₁.Z Z₂.Z) = M.nIso Z₁ Z₂
end Props
section Lemmas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end Lemmas
end Formalism.L2.SG.LocalCountModules.LocCntCommon


