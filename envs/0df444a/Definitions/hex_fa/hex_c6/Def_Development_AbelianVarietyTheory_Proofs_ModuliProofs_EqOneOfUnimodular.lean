-- Prove2me | Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:48:36.325748+00:00
-- url     : https://prove2.me/theorems/fac69f4a-b288-4a93-97a7-eb407f20564d
-- title:
--   Eq One Of Unimodular
-- statement:
--   Definitions and structural lemmas for Eq One Of Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOneOfUnimodular.lean

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.MatrixBundle
section Algebra
variable {H M : Type*} [CommGroup H] [AddCommGroup M] {n : ℕ}
def form (B : H → H → M) (W : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → H) : M :=
  ∑ uv : Fin n × Fin n, W uv.1 uv.2 • B (x uv.1) (y uv.2)
variable {B : H → H → M} (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
include hB hs
end Algebra
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
def pairCls (p : Pic (A ⊗ A).left) {T : Over S} (x y : T ⟶ A) : Pic T.left := pull (lift x y).left p
abbrev matLB (P : LB (A ⊗ A).left) (pr : Fin n → (G ⟶ A)) (W : Matrix (Fin n) (Fin n) ℤ) : LB G.left :=
  LB.LinComb P (K := Fin n × Fin n) (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
def coord (pr : Fin n → (G ⟶ A)) {T : Over S} (x : T ⟶ G) : Fin n → (T ⟶ A) := fun u => x ≫ pr u
structure IsSymBilin (p : Pic (A ⊗ A).left) : Prop where
  mul : ∀ (T : Over S) (x x' y : T ⟶ A), pairCls p (x * x') y = pairCls p x y + pairCls p x' y
  symm : ∀ (T : Over S) (x y : T ⟶ A), pairCls p x y = pairCls p y x
variable (hb : IsSymBilin (cls P hP)) (hpr : ∀ u, IsMonHom (pr u))
include hb hpr
end GlobalTheory.MatrixBundle


