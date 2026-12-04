-- Prove2me | Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:09.911019+00:00
-- url     : https://prove2.me/theorems/45e86ab2-037e-575a-87e8-4b61fd939f33
-- title:
--   Exists Type Dimension And Local Integrals Degree One
-- statement:
--   Definitions and structural lemmas for Exists Type Dimension And Local Integrals Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypeDimensionAndLocalIntegralsDegreeOne.lean

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
namespace GlobalTheory.TypeStep
section Gen
variable {F : Type} [Field F] {r c : ℕ}
def levA (p : GL (Fin (r + c)) F) : GL (Fin r) F :=
  open Classical in
  if h : (bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
def levD (p : GL (Fin (r + c)) F) : GL (Fin c) F :=
  open Classical in
  if h : (bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
def chiP (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) (p : GL (Fin (r + c)) F) : ℂ :=
  ((nrm (bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ^ ((c : ℝ) / 2) *
    nrm (bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
    chi0 δ (bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F)).det
end Gen
section Constr
variable {F : Type} [Field F] (O : Subring F) (ϖ : F) (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)) (v₀ : V)
def PJset (r c : ℕ) : Set (GL (Fin (r + c)) F) :=
  {g | ∃ p : GL (Fin (r + c)) F, bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 ∧ ∃ k ∈ parJ O ϖ r c, g = p * k}
def fvec (g : GL (Fin (r + c)) F) : V :=
  open Classical in
  if h : g ∈ PJset O ϖ r c then
    (chiP nrm δ h.choose * lamJ δ h.choose_spec.2.choose) • ρ (levA h.choose, levD h.choose) v₀
  else 0
variable {O ϖ nrm δ ρ v₀}
end Constr
section Mem
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
end Mem
section Adic
variable {L : Type} [Field L] [NumberField L]
end Adic
section Final
variable {L : Type} [Field L] [NumberField L]
end Final
section Haar
variable {L : Type} [Field L] [NumberField L]
end Haar
end GlobalTheory.TypeStep


