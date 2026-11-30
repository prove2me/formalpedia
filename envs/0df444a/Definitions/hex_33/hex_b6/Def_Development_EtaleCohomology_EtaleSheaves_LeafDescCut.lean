-- Prove2me | Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafDescCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:16.170151+00:00
-- url     : https://prove2.me/theorems/33b64673-cdb1-5035-8ce7-7da4d72c129f
-- title:
--   Leaf Desc Cut
-- statement:
--   Definitions and structural lemmas for Leaf Desc Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
namespace LateralTheory.E.LeafDescCut
def d0 (A : Type) [CommRing A] (U : Cov A) : U.B →ₐ[A] U.B ⊗[A] U.B := Algebra.TensorProduct.includeRight
def d1 (A : Type) [CommRing A] (U : Cov A) : U.B →ₐ[A] U.B ⊗[A] U.B := Algebra.TensorProduct.includeLeft
def p12 (A : Type) [CommRing A] (U : Cov A) : U.B ⊗[A] U.B →ₐ[A] U.B ⊗[A] (U.B ⊗[A] U.B) :=
  Algebra.TensorProduct.map (AlgHom.id A U.B) Algebra.TensorProduct.includeLeft
def p13 (A : Type) [CommRing A] (U : Cov A) : U.B ⊗[A] U.B →ₐ[A] U.B ⊗[A] (U.B ⊗[A] U.B) :=
  Algebra.TensorProduct.map (AlgHom.id A U.B) Algebra.TensorProduct.includeRight
def p23 (A : Type) [CommRing A] (U : Cov A) : U.B ⊗[A] U.B →ₐ[A] U.B ⊗[A] (U.B ⊗[A] U.B) :=
  Algebra.TensorProduct.includeRight
def cob1 (A : Type) [CommRing A] (U : Cov A) : (U.B ⊗[A] U.B)ˣ →* (U.B ⊗[A] (U.B ⊗[A] U.B))ˣ :=
  Units.map (p13 A U : U.B ⊗[A] U.B →* U.B ⊗[A] (U.B ⊗[A] U.B)) /
    (Units.map (p12 A U : U.B ⊗[A] U.B →* U.B ⊗[A] (U.B ⊗[A] U.B)) *
      Units.map (p23 A U : U.B ⊗[A] U.B →* U.B ⊗[A] (U.B ⊗[A] U.B)))
def cob0 (A : Type) [CommRing A] (U : Cov A) : U.Bˣ →* (U.B ⊗[A] U.B)ˣ :=
  Units.map (d0 A U : U.B →* U.B ⊗[A] U.B) / Units.map (d1 A U : U.B →* U.B ⊗[A] U.B)
def Z1 (A : Type) [CommRing A] (U : Cov A) : Subgroup (U.B ⊗[A] U.B)ˣ := (cob1 A U).ker
def B1 (A : Type) [CommRing A] (U : Cov A) : Subgroup (U.B ⊗[A] U.B)ˣ := (cob0 A U).range
abbrev Cech (A : Type) [CommRing A] (U : Cov A) : Type := Additive (Z1 A U ⧸ (B1 A U).subgroupOf (Z1 A U))
def cls (A : Type) [CommRing A] (U : Cov A) (u : Z1 A U) : Cech A U := Additive.ofMul (QuotientGroup.mk u)
def tmap (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) : (U.B ⊗[A] U.B)ˣ →* (V.B ⊗[A] V.B)ˣ :=
  Units.map (Algebra.TensorProduct.map g g : U.B ⊗[A] U.B →* V.B ⊗[A] V.B)
def LeafZMap : Prop := ∀ (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) (u : (U.B ⊗[A] U.B)ˣ),
  u ∈ Z1 A U → tmap A U V g u ∈ Z1 A V
abbrev g3 (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) :
    U.B ⊗[A] (U.B ⊗[A] U.B) →ₐ[A] V.B ⊗[A] (V.B ⊗[A] V.B) :=
  Algebra.TensorProduct.map g (Algebra.TensorProduct.map g g)
def LeafDescH : Prop := Hyps → ∀ (A : Type) [CommRing A], ∃ c : ∀ U : Cov A, Cech A U ≃+ kerH A U,
  ∀ (U V : Cov A) (g : U.B →ₐ[A] V.B) (u : Z1 A U) (v : Z1 A V), (v : (V.B ⊗[A] V.B)ˣ) = tmap A U V g u →
    (c V (cls A V v) : H ℤ (sp A) Gm 1) = c U (cls A U u)
def LeafDescP : Prop := ∀ (A : Type) [CommRing A], ∃ c : ∀ U : Cov A, Cech A U ≃+ kerP A U,
  ∀ (U V : Cov A) (g : U.B →ₐ[A] V.B) (u : Z1 A U) (v : Z1 A V), (v : (V.B ⊗[A] V.B)ˣ) = tmap A U V g u →
    (c V (cls A V v) : Additive (CommRing.Pic A)) = c U (cls A U u)
end LateralTheory.E.LeafDescCut


