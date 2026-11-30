-- Prove2me | Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SemiSemi
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SemiSemi
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:32.224393+00:00
-- url     : https://prove2.me/theorems/f40fdda7-3a3a-52ad-8634-ea8fd7d1eb99
-- title:
--   Semi Semi
-- statement:
--   Definitions and structural lemmas for Semi Semi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LocalOrbitCounts/SemiSemi.lean

import Definitions.hex_11.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalingExistence_ExistsScale
import Theorems.hex_2a.hex_e4.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc Matrix
namespace UpperTheory.V.Z.Sym.Loc.FU
def Bd (O : Type) [CommRing O] {ι A : Type} [CommRing A] [Algebra O A] (f : ι → A) : Prop :=
  ∃ N : O, N ≠ 0 ∧ ∀ i, IsIntegral O (N • f i)
section Bd
variable {O : Type} [CommRing O] [IsDomain O] {ι A B : Type} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
  {f g : ι → A}
omit [IsDomain O] in
theorem Bd.star {R : Type} [CommRing R] [Algebra O R] {a b : R} {f : ι → QuadraticAlgebra R a b} (hf : Bd O f) :
    Bd O fun i => star (f i) := by
  obtain ⟨M, hM, hf⟩ := hf
  refine ⟨M, hM, fun i => ?_⟩
  convert isIntegral_star_quad (hf i) using 1
  ext <;> simp
end Bd
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K} {ι : Type}
instance : Module.Finite K (EL Δ τ) := Module.Finite.trans (Lsq K Δ) (EL Δ τ)
theorem sg_mul (x y : EL Δ τ) : sigL (x * y) = sigL x * sigL y := by
  ext <;> simp [sigL] <;> ring
variable (O) in
def sigA : EL Δ τ →ₐ[O] EL Δ τ where
  toFun := sigL
  map_one' := by ext <;> simp [sigL, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' := sg_mul
  map_zero' := by ext <;> simp [sigL]
  map_add' x y := by ext <;> simp [sigL, add_comm]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply O (Lsq K Δ) (EL Δ τ), IsScalarTower.algebraMap_apply O K (Lsq K Δ)]
    ext <;> simp [sigL]
variable (O Δ) in
def ofA : Etau K τ →ₐ[O] EL Δ τ where
  toFun := ofE Δ
  map_one' := by ext <;> simp [ofE, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp [ofE]
  map_zero' := by ext <;> simp [ofE]
  map_add' x y := by ext <;> simp [ofE]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply O (Lsq K Δ) (EL Δ τ), IsScalarTower.algebraMap_apply O K (Lsq K Δ),
      IsScalarTower.algebraMap_apply O K (Etau K τ)]
    ext <;> simp [ofE]
def cmp (b : Bool) (x : EL Δ τ) : Etau K τ := if b then ⟨x.re.re, x.im.re⟩ else ⟨x.re.im, x.im.im⟩
end UpperTheory.V.Z.Sym.Loc.FU


