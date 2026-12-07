-- Prove2me | Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:06.407895+00:00
-- url     : https://prove2.me/theorems/42632c58-ce88-5e81-8e02-715056ac1d25
-- title:
--   Single Mul Single
-- statement:
--   Definitions and structural lemmas for Single Mul Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_ThKEst_Sieg_realAd_inf
import Theorems.hex_07.hex_16.Thm_PositivityTheory_ThKEst_Sieg_realAd_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelConj
section Alg
variable {R : Type} [CommRing R] {n r : ℕ}
abbrev Idx (r : ℕ) : Type := Fin r ⊕ (Unit ⊕ Fin r)
def rk : Idx r → ℕ
  | .inl i => i.val
  | .inr (.inl _) => r
  | .inr (.inr i) => 2 * r - i.val
def dl (s : Fin r → ℝ) : Idx r → ℝ
  | .inl i => s i
  | .inr (.inl _) => 0
  | .inr (.inr i) => - s i
def pr (X Y : Matrix (Fin n) (Fin r) R) (X' Y' : Matrix (Fin r) (Fin n) R) : Idx r → Matrix (Fin n) (Fin n) R
  | .inl i => X * Matrix.single i i (1 : R) * Y'
  | .inr (.inl _) => 1 - X * Y' - Y * X'
  | .inr (.inr i) => Y * Matrix.single i i (1 : R) * X'
end Alg
section Cone
end Cone
section Ad
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' realAd_inf realAd_snd)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (realAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
variable (σ J X Y) in

def Pj : Idx r → Matrix (Fin n) (Fin n) (AF F ⊗[F] E) :=
  pr (adMat F X) (adMat F Y) (cT (sigR (AF F) σ) (adMat F X) * JR (F := F) (AF F) J)
    (cT (sigR (AF F) σ) (adMat F Y) * JR (F := F) (AF F) J)
variable (F E) in

def eA (x : ℝ) : AF F ⊗[F] E := algebraMap (AF F) (AF F ⊗[F] E) (1 + realAd F (x - 1))
variable (σ J X Y) in

def Psi (q : (Idx r → Idx r → ℝ) × GAd σ J) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E) :=
  ∑ α, ∑ β, eA F E (q.1 α β) • (Pj σ J X Y α * (matHom _ σ J q.2).1 * Pj σ J X Y β)
end Ad
end GlobalTheory.CompanionTheory.SiegelConj
end


