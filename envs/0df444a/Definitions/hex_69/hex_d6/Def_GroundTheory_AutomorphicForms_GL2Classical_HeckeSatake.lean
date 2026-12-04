-- Prove2me | Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
-- name    : GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:32:13.755142+00:00
-- url     : https://prove2.me/theorems/69d6b342-182b-5aaf-ac7e-d2091c09b833
-- title:
--   Hecke Satake
-- statement:
--   Definitions and structural lemmas for Hecke Satake, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeSatake.lean

import Mathlib
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm ValuativeRel Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm Rat.HeightOneSpectrum
variable (p : ℕ) [hp : Fact p.Prime]
def placeAt : HeightOneSpectrum (𝓞 ℚ) := (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩
variable {p}
variable (p)
abbrev Qp : Type := (placeAt p).adicCompletion ℚ
abbrev locMat (γ : GL (Fin 2) ℚ) : GL (Fin 2) (Qp p) :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ (Qp p)) γ
def toInts (x : 𝒪[Qp p]) : (placeAt p).adicCompletionIntegers ℚ :=
  ⟨x, (GroundTheory.Global.mem_valuationInteger_iff (placeAt p) (x : Qp p)).1 x.2⟩
def ofInts (y : (placeAt p).adicCompletionIntegers ℚ) : 𝒪[Qp p] :=
  ⟨(y : Qp p), (GroundTheory.Global.mem_valuationInteger_iff (placeAt p) (y : Qp p)).2 y.2⟩
theorem toInts_mul (x y : 𝒪[Qp p]) : toInts p (x * y) = toInts p x * toInts p y := Subtype.ext rfl
def integersMulEquiv : 𝒪[Qp p] ≃* (placeAt p).adicCompletionIntegers ℚ :=
  { toFun := toInts p, invFun := ofInts p, left_inv := fun _ => Subtype.ext rfl,
    right_inv := fun _ => Subtype.ext rfl, map_mul' := toInts_mul p }
variable {N : ℕ} [NeZero N]
open Spherical Iwasawa
def localRightRep : Representation ℂ (GL (Fin 2) (Qp p)) (AdelicGL ℚ 2 → ℂ) :=
  finRightRep.comp (localEmbedding (placeAt p))
variable {k : ℤ}
variable [MeasurableSpace (GL (Fin 2) (Qp p))] [BorelSpace (GL (Fin 2) (Qp p))]
  (μ : Measure (GL (Fin 2) (Qp p))) [μ.IsHaarMeasure]
end GL2Classical
end
end GroundTheory.Automorphic


