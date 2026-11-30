-- Prove2me | Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- name    : GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:47.285416+00:00
-- url     : https://prove2.me/theorems/bb429800-0c24-4777-8a8f-0733fec8e171
-- title:
--   Adelic Char Local
-- statement:
--   Definitions and structural lemmas for Adelic Char Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open Classical in

def finiteAdeleSingleAdd (v : HeightOneSpectrum (𝓞 K)) :
    v.adicCompletion K →+ FiniteAdeleRing (𝓞 K) K where
  toFun x := RestrictedProduct.single
    (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletionIntegers K) v x
  map_zero' := Subtype.ext (Pi.single_zero (M := fun u : HeightOneSpectrum (𝓞 K) =>
    u.adicCompletion K) v)
  map_add' x y := Subtype.ext (Pi.single_add (f := fun u : HeightOneSpectrum (𝓞 K) =>
    u.adicCompletion K) v x y)
def finiteAdeleInr : FiniteAdeleRing (𝓞 K) K →+ 𝔸[K] :=
  (AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) :
    FiniteAdeleRing (𝓞 K) K →+ InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
def finitePlaceIncl (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletion K →+ 𝔸[K] :=
  finiteAdeleInr.comp (finiteAdeleSingleAdd v)
open Classical in

def infinitePlaceIncl (w : InfinitePlace K) : w.Completion →+ 𝔸[K] :=
  ((AddMonoidHom.single (fun u : InfinitePlace K => u.Completion) w).prod 0 :
    w.Completion →+ InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
def infiniteAdeleInl : InfiniteAdeleRing K →+ 𝔸[K] :=
  (AddMonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) :
    InfiniteAdeleRing K →+ InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
variable (K) in

def localAdelicChar (v : HeightOneSpectrum (𝓞 K)) : AddChar (v.adicCompletion K) Circle :=
  (adelicChar K).compAddMonoidHom (finitePlaceIncl v)
variable (K) in

def infiniteAdelicChar (w : InfinitePlace K) : AddChar w.Completion Circle :=
  (adelicChar K).compAddMonoidHom (infinitePlaceIncl w)
end
end GroundTheory.Global


