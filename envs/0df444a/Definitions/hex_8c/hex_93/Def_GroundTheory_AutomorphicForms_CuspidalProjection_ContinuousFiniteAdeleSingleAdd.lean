-- Prove2me | Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
-- name    : GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:43:10.618604+00:00
-- url     : https://prove2.me/theorems/8c938bc8-1b42-5e9b-b150-c6a4031ad803
-- title:
--   Continuous Finite Adele Single Add
-- statement:
--   Definitions and structural lemmas for Continuous Finite Adele Single Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
def adeleSingle : v.adicCompletion K →+ 𝔸[K] :=
  (AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).comp
    (GroundTheory.Global.finiteAdeleSingleAdd v)
def evAt : 𝔸[K] →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v).comp
    (RingHom.snd _ _)
def compAt : AdelicGLn.AdelicGL K n →* GL (Fin n) (v.adicCompletion K) :=
  (RestrictedProduct.evalMonoidHom (fun w : HeightOneSpectrum (𝓞 K) => GL (Fin n) (w.adicCompletion K)) v).comp
    ((MonoidHom.snd _ _).comp (AdelicGLn.restrictedProductEquiv K n).toMonoidHom)
def awayAt : 𝔸[K] →+*
    InfiniteAdeleRing K × ((w : {w : HeightOneSpectrum (𝓞 K) // w ≠ v}) → w.1.adicCompletion K) :=
  (RingHom.fst _ _).prod (RingHom.pi fun w =>
    (RestrictedProduct.evalRingHom (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) w.1).comp
      (RingHom.snd _ _))
def AgreeAway (g g' : AdelicGLn.AdelicGL K n) : Prop :=
  (awayAt v).mapMatrix (g : AdelicGLn.AdelicMatrix K n) =
    (awayAt v).mapMatrix (g' : AdelicGLn.AdelicMatrix K n)
variable (n r) in

def unipAt (y : UPos n r → v.adicCompletion K) : normOneGL K n :=
  unipOne K n r fun p => adeleSingle v (y p)
def unipCoord (g : normOneGL K n) : UPos n r → v.adicCompletion K := fun p =>
  (compAt v (g : AdelicGLn.AdelicGL K n) : GL (Fin n) (v.adicCompletion K)) p.1.1 p.1.2
end CuspidalProjection
end
end GroundTheory.Automorphic


