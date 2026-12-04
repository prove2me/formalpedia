-- Prove2me | Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
-- name    : Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:23:13.307149+00:00
-- url     : https://prove2.me/theorems/1f4f0de8-c2c7-517f-80e7-c5534eb4b2ec
-- title:
--   Cx Pass Sand
-- statement:
--   Definitions and structural lemmas for Cx Pass Sand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Theorems.hex_4e.hex_bf.Thm_Formalism_DivisionValues_star_mulVec_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
section Gen
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
def IsPr (H : Matrix (Fin n) (Fin n) K) (W : Submodule K (Fin n → K)) (u p : Fin n → K) : Prop :=
  p ∈ W ∧ ∀ w ∈ W, star w ⬝ᵥ H *ᵥ (u - p) = 0
theorem star_mulVec_dot {m : ℕ} (A : Matrix (Fin n) (Fin m) K) (y : Fin m → K) (v : Fin n → K) :
    star (A *ᵥ y) ⬝ᵥ v = star y ⬝ᵥ Aᴴ *ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
theorem IsPr.map {H : Matrix (Fin n) (Fin n) K} {W : Submodule K (Fin n → K)} {u p : Fin n → K}
    (h : IsPr H W u p) {M M' : Matrix (Fin n) (Fin n) K} (hM : ∀ x ∈ W, M *ᵥ x ∈ W)
    (hM' : ∀ x ∈ W, M' *ᵥ x ∈ W) (hadj : H * M = M'ᴴ * H) : IsPr H W (M *ᵥ u) (M *ᵥ p) := by
  refine ⟨hM p h.1, fun w hw => ?_⟩
  rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hadj, ← Matrix.mulVec_mulVec, ← star_mulVec_dot]
  exact h.2 _ (hM' w hw)
end Gen
section Aniso
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
end Aniso
section Lv
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
def Wl (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) : Submodule K (Fin B.S.dim → K) :=
  B.coord Z ⊓ LinearMap.range (B.vE ℓ).mulVecLin
def Phi (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (f : Fin (B.nV ℓ) → K) : Fin B.S.dim → K :=
  B.vE ℓ *ᵥ (B.zE ℓ Z *ᵥ (B.Pq ℓ Z *ᵥ f))
end Lv
section Main
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (hOk : B.Ok s)
  {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms)
  (hZ : ∀ g : G, Z ≤ Z.comap (B.r g)) (P : Subgroup G) (ψ : P →* Kˣ)
end Main
end Formalism.IndefR.CxPass.Sand
namespace Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
namespace Sand
section Glue
variable {K : Type} [Field K] [NumberField K]
end Glue
end Sand
namespace In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
section Prin
variable {I} {s : ℕ} (hH : I.Hyp s)
include hH
end Prin
end In
end Formalism.IndefR.CxPass


