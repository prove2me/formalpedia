-- Prove2me | Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:52:03.827722+00:00
-- url     : https://prove2.me/theorems/b8e6b6b4-0abf-5848-9187-4efb70567bbe
-- title:
--   GJGlobal Lattice
-- statement:
--   Definitions and structural lemmas for GJGlobal Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
def infNorm (X : Matrix (Fin n) (Fin n) 𝔸[K]) : ℝ :=
  ∑ i, ∑ j, ∑ w : InfinitePlace K, ‖(X i j).1 w‖
section Majorant
variable {ι : Type*} [Fintype ι]
end Majorant
variable {n : ℕ}
def IsInBox (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (X : Matrix (Fin n) (Fin n) 𝔸[K]) : Prop :=
  ∀ i j, (X i j).2 ∈ idealFiniteAdeles I
def finMat (X : Matrix (Fin n) (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸ᶠ[K] :=
  X.map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K])
def latticeWeight (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : ℕ) (ξ : Matrix (Fin n) (Fin n) K) : ℝ :=
  if ∀ i j, ξ i j ∈ (J : FractionalIdeal (𝓞 K)⁰ K) then ((1 + infNorm (ratMat ξ)) ^ M)⁻¹ else 0
def twistedWeight (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : ℕ) (x y : AdelicGLn.AdelicGL K n)
    (ξ : Matrix (Fin n) (Fin n) K) : ℝ :=
  ((1 + infNorm (((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
      (y : Matrix (Fin n) (Fin n) 𝔸[K]))) ^ M)⁻¹ *
    (if IsInBox I (((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
      (y : Matrix (Fin n) (Fin n) 𝔸[K])) then 1 else 0)
def centralScale (n : ℕ) (t : {r : ℝ // 0 < r}) : ℝ :=
  (t : ℝ) ^ ((n * Module.finrank ℚ K : ℝ))⁻¹
end GJGlobal
end
end GroundTheory.Automorphic


