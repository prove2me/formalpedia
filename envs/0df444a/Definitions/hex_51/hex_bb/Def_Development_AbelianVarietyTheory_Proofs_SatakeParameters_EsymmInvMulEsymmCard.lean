-- Prove2me | Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:52:08.372657+00:00
-- url     : https://prove2.me/theorems/51bbc6c3-19d0-54e8-b6fb-702df097732f
-- title:
--   Esymm Inv Mul Esymm Card
-- statement:
--   Definitions and structural lemmas for Esymm Inv Mul Esymm Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
def tinv : GL (Fin r) K →* GL (Fin r) K where
  toFun g := ⟨((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K)ᵀ, (g : Matrix (Fin r) (Fin r) K)ᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := by ext i j; simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by ext : 1; simp [_root_.mul_inv_rev, transpose_mul]
def scalGL (c : Kˣ) : GL (Fin r) K :=
  Units.map (Matrix.scalar (Fin r) : K →+* Matrix (Fin r) (Fin r) K).toMonoidHom c
end GlobalTheory.SatakeInv


