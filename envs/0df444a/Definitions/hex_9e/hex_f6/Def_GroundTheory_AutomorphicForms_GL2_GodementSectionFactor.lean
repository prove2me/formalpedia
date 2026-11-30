-- Prove2me | Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- name    : GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:06.590918+00:00
-- url     : https://prove2.me/theorems/9ef6d157-724e-5bdb-9365-aa6f58335273
-- title:
--   Godement Section Factor
-- statement:
--   Definitions and structural lemmas for Godement Section Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionFactor.lean

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
namespace GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
def adeleAt (v : HeightOneSpectrum (𝓞 K)) : FiniteAdeleRing (𝓞 K) K →+* v.adicCompletion K :=
  RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (𝓞 K) ↦ w.adicCompletion K) v
def glAt (v : HeightOneSpectrum (𝓞 K)) :
    GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) →* GL (Fin 2) (v.adicCompletion K) :=
  Matrix.GeneralLinearGroup.map (adeleAt v)
def vecAt (v : HeightOneSpectrum (𝓞 K)) (x : Fin 2 → FiniteAdeleRing (𝓞 K) K) :
    Fin 2 → v.adicCompletion K :=
  fun i ↦ x i v
def awayIntegral (S : Finset (HeightOneSpectrum (𝓞 K))) :
    AddSubgroup (FiniteAdeleRing (𝓞 K) K) where
  carrier := {a | ∀ v ∉ S, a v ∈ v.adicCompletionIntegers K}
  add_mem' ha hb v hv := add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := zero_mem (v.adicCompletionIntegers K)
  neg_mem' ha v hv := neg_mem (ha v hv)
def awayBox (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Fin 2 → FiniteAdeleRing (𝓞 K) K) :=
  {x | ∀ i, x i ∈ awayIntegral S}
def restrictedTensor2 (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Ψ : ∀ v : S, (Fin 2 → v.1.adicCompletion K) → ℂ) :
    (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ :=
  (awayBox S).indicator fun x ↦ ∏ v : S, Ψ v (vecAt v.1 x)
def localChar (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* ℂˣ :=
  Circle.toUnits.comp (χ.localComponent v : (v.adicCompletion K)ˣ →* Circle)
def partAt (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (FiniteAdeleRing (𝓞 K) K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  ∏ v ∈ S, (finiteUnitsSingle v).comp (finiteComponent v)
def awayPart (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (FiniteAdeleRing (𝓞 K) K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  MonoidHom.id _ / partAt S
def partialLFunction (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (z : ℂ) : ℂ :=
  ∑' I : Ideal (𝓞 K), (if ∀ v ∈ S, ¬ v.asIdeal ∣ I then χ.coeff I else 0) *
    (Ideal.absNorm I : ℂ) ^ (-z)
def awayFactor (μ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (z : ℂ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) : ℂ :=
  (if (b : FiniteAdeleRing (𝓞 K) K) ∈ awayIntegral S then 1 else 0) *
    (μ.toIdele (ofFinite (awayPart S b)) : ℂ) *
      ((finiteModule (ofFinite (awayPart S b)) : ℝ) : ℂ) ^ z
def awayOrderTerm (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (z : ℂ)
    (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : ℂ :=
  if (∀ v, 0 ≤ n v) ∧ ∀ v ∈ S, n v = 0 then
    χ.coeff (idealOfExponents n) * (Ideal.absNorm (idealOfExponents n) : ℂ) ^ (-z) else 0
end
end GroundTheory.Automorphic.GodementSection


