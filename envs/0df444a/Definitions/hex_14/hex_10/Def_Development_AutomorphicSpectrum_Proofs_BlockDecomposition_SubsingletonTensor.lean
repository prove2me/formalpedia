-- Prove2me | Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:26.048552+00:00
-- url     : https://prove2.me/theorems/14106355-72d7-5b94-bc25-2f0892ef2f8b
-- title:
--   Subsingleton Tensor
-- statement:
--   Definitions and structural lemmas for Subsingleton Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubsingletonTensor.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
namespace GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
section Cxs
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
def Lin {K : ι → Cx.{w} R} {K' : Cx.{w'} R'} (φ : ∀ i, N i → Cx.Hom (K i) K' σ) : Prop :=
  (∀ i n n' k x, (φ i (n + n')).f k x = (φ i n).f k x + (φ i n').f k x) ∧
    ∀ i (r : R) n k x, (φ i (r • n)).f k x = σ r • (φ i n).f k x
def BC [DecidableEq ι] {K : ι → Cx.{w} R} {K' : Cx.{w'} R'} (φ : ∀ i, N i → Cx.Hom (K i) K' σ) : Prop :=
  ∀ j, Tens R (N := N) (M := fun i => (K i).H j) (M' := K'.H j) fun i n x => (φ i n).mapH j x
def prodCx (K L : Cx.{w} R) : Cx.{w} R where
  X n := K.X n × L.X n
  d n := (K.d n).prodMap (L.d n)
  dd n x := Prod.ext (K.dd n x.1) (L.dd n x.2)
def prodHom {K L : Cx.{w} R} {K' L' : Cx.{w'} R'} (φ : Cx.Hom K K' σ) (ψ : Cx.Hom L L' σ) :
    Cx.Hom (prodCx K L) (prodCx K' L') σ where
  f n :=
    { toFun := fun x => (φ.f n x.1, ψ.f n x.2)
      map_add' := fun x y => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r x => Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _) }
  comm n x := Prod.ext (φ.comm n x.1) (ψ.comm n x.2)
def inlHom (K L : Cx.{w} R) : Cx.Hom K (prodCx K L) (RingHom.id R) where
  f n := LinearMap.inl R (K.X n) (L.X n)
  comm n x := Prod.ext rfl (map_zero (L.d n))
def sndHom (K L : Cx.{w} R) : Cx.Hom (prodCx K L) L (RingHom.id R) where
  f n := LinearMap.snd R (K.X n) (L.X n)
  comm n x := rfl
end Cxs
end GlobalTheory.CompanionTheory.CosieveBC


