-- Prove2me | Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:33.2695+00:00
-- url     : https://prove2.me/theorems/af07ec4d-fa06-5f93-aa05-f733fc387cfb
-- title:
--   Rankin Selberg Third Of Second Fourth
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Third Of Second Fourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def pf (ψ : AddChar F Circle) (φ : (Fin 2 → F) → ℂ) (u t : F) : ℂ :=
  ∫ y, φ ![u, y] * (ψ (-(y * t)) : ℂ) ∂selfDualMeasure ψ
def wt (n : ℤ) (τ : ℝ) (u : Fˣ) : ℝ := (valBall F n : Set F).indicator (fun _ => (1 : ℝ)) (u : F) * (modulus (u : F) : ℝ) ^ τ
def Jf (ψ : AddChar F Circle) (ν c : Fˣ →* ℂˣ) (s : ℂ) (φ₁ φ₃ : (Fin 2 → F) → ℂ) (t₁ t₃ : F) : ℂ :=
  ∫ p : F × F, φ₁ ![t₁, p.1] * conj (φ₃ ![t₃, p.2]) * Kr ν c s ![t₁, p.1] ![0, 1] ![t₃, p.2]
    ∂((selfDualMeasure ψ).prod (selfDualMeasure ψ))
def Rr : F × F × F × F ≃ᵐ (Fin 2 → F) × (Fin 2 → F) :=
  ((MeasurableEquiv.refl F).prodCongr MeasurableEquiv.prodAssoc.symm).trans
    (((MeasurableEquiv.refl F).prodCongr ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl F))).trans
      (((MeasurableEquiv.refl F).prodCongr MeasurableEquiv.prodAssoc).trans
        (MeasurableEquiv.prodAssoc.symm.trans
          ((MeasurableEquiv.finTwoArrow (α := F)).symm.prodCongr (MeasurableEquiv.finTwoArrow (α := F)).symm))))
def Tt (ψ : AddChar F Circle) (ν c : Fˣ →* ℂˣ) (s : ℂ) (φ₁ φ₃ : (Fin 2 → F) → ℂ) (p : Fˣ × Fˣ × Fˣ) : ℂ :=
  ((c p.1 : ℂˣ) : ℂ) * mp p.1 s * ((((ν p.2.1 : ℂˣ) : ℂ) * pf ψ φ₁ p.2.1 ((p.1 * p.2.1⁻¹ : Fˣ) : F)) *
    conj (((ν p.2.2 : ℂˣ) : ℂ) * pf ψ φ₃ p.2.2 ((p.1 * p.2.2⁻¹ : Fˣ) : F)))
end GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals


