-- Prove2me | Definitions.hex_ae.hex_a9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_CrdcTemperate
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_CrdcTemperate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:28.420059+00:00
-- url     : https://prove2.me/theorems/aea9b4f4-a648-55fe-93f3-dc6cf3ae9d05
-- title:
--   Crdc Temperate
-- statement:
--   Definitions and structural lemmas for Crdc Temperate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/CrdcTemperate.lean

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix LineDeriv
namespace Ad3.K.LC
def eU (z : ℂ) (r : Fin 2) (c : Fin 3) : M23 × (Fin 2 → ℂ) := (fun r' c' => if r' = r ∧ c' = c then z else 0, 0)
def pol (i j : Fin 3) (X : M23) : M23 := fun r c => if c = j then X r i else 0
def crd (r : Fin 2) (i : Fin 3) (p : M23 × (Fin 2 → ℂ)) : ℂ := p.1 r i
def crdc (r : Fin 2) (i : Fin 3) (p : M23 × (Fin 2 → ℂ)) : ℂ := (starRingEnd ℂ) (p.1 r i)
def dz (r : Fin 2) (c : Fin 3) : Sw →L[ℂ] Sw :=
  (2 : ℂ)⁻¹ • (lineDerivOpCLM ℂ Sw (eU 1 r c) - Complex.I • lineDerivOpCLM ℂ Sw (eU Complex.I r c))
def dzb (r : Fin 2) (c : Fin 3) : Sw →L[ℂ] Sw :=
  (2 : ℂ)⁻¹ • (lineDerivOpCLM ℂ Sw (eU 1 r c) + Complex.I • lineDerivOpCLM ℂ Sw (eU Complex.I r c))
def PHc (i j : Fin 3) : Sw →L[ℂ] Sw :=
  (∑ r : Fin 2, (SchwartzMap.smulLeftCLM ℂ (crd r i)).comp (dz r j)) + if i = j then ContinuousLinearMap.id ℂ Sw else 0
def PAc (i j : Fin 3) : Sw →L[ℂ] Sw :=
  (∑ r : Fin 2, (SchwartzMap.smulLeftCLM ℂ (crdc r i)).comp (dzb r j)) + if i = j then ContinuousLinearMap.id ℂ Sw else 0
def PH (i j : Fin 3) : Module.End ℂ Sw := (PHc i j).toLinearMap
def PA (i j : Fin 3) : Module.End ℂ Sw := (PAc i j).toLinearMap
def HasDer : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (Ψ : Sw) (g : GL (Fin 3) ℂ), ∃ L : complexMatrix3 →L[ℝ] ℂ,
  HasFDerivAt (extC (sec k Ψ)) L (Matrix.of.symm (g : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    ∀ m : complexMatrix3, L m = ∑ i, ∑ j, ((((g⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.of m) i j * sec k (PH i j Ψ) g +
      (starRingEnd ℂ) ((((g⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.of m) i j) * sec k (PA i j Ψ) g)
end Ad3.K.LC


