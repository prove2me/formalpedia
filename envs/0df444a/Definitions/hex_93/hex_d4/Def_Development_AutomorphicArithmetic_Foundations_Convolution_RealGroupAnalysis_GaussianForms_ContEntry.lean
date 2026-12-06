-- Prove2me | Definitions.hex_93.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ContEntry
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ContEntry
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:10:20.010423+00:00
-- url     : https://prove2.me/theorems/93d47a9a-4b6b-513d-b6d6-d46936358e94
-- title:
--   Cont Entry
-- statement:
--   Definitions and structural lemmas for Cont Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/ContEntry.lean

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
namespace UpperTheory.ConvolutionTheory.R2.C.NearIdentityUnipotents
variable {F : Type} [Field F] [NumberField F]
noncomputable def fstR : A F →+* InfiniteAdeleRing F :=
  RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
noncomputable def eI (h : G1 F) : InfiniteAdeleRing F := fun v => ((h 1 1).1 v)⁻¹
theorem eI_mul {h : G1 F} (hu : ∀ v, (h 1 1).1 v ≠ 0) : eI h * (h 1 1).1 = 1 := by
  funext v
  exact inv_mul_cancel₀ (hu v)
noncomputable def aU (h : G1 F) : (A F)ˣ :=
  if hu : ∀ v, (h 1 1).1 v ≠ 0 then
    ⟨(eI h, 1), ((h 1 1).1, 1), Prod.ext (eI_mul hu) (mul_one _),
      Prod.ext ((mul_comm _ _).trans (eI_mul hu)) (mul_one _)⟩
  else 1
noncomputable def bU (h : G1 F) : A F := ((h 0 1).1 * eI h, 0)
noncomputable def cU (h : G1 F) : A F := (-(h 1 0).1 * eI h, 0)
noncomputable def pU (b : A F) (a : (A F)ˣ) (c : A F) : G1 F :=
  nU b * mD a * wW F * nU c * (wW F)⁻¹
noncomputable def kU (h : G1 F) : G1 F := (pU (bU h) (aU h) (cU h))⁻¹ * h
end UpperTheory.ConvolutionTheory.R2.C.NearIdentityUnipotents


