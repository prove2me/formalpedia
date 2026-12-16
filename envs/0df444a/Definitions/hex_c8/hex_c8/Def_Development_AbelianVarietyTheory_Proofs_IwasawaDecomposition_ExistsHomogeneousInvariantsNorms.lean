-- Prove2me | Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:28:53.645584+00:00
-- url     : https://prove2.me/theorems/c8c8ccfd-3bfa-5259-a007-e75035eabf86
-- title:
--   Exists Homogeneous Invariants Norms
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Invariants Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.NormFam
end GlobalTheory.NormFam
namespace GlobalTheory.NormFam
section Gauss
variable {C : Type} [NormedField C]
end Gauss
end GlobalTheory.NormFam
namespace GlobalTheory.NormFam
section Hom
variable {σ R S : Type} [CommRing R] [CommRing S]
def CoeffsHom (a : ℕ) (p : Polynomial (MvPolynomial σ R)) : Prop :=
  ∀ i, (p.coeff i).IsHomogeneous a
end Hom
end GlobalTheory.NormFam
namespace GlobalTheory.NormFam
section Pack
variable {A' R C σ J : Type} [CommRing A'] [CommRing R] [CommRing C] [Fintype σ] [Fintype J]
noncomputable def pack (e : J → ℕ) (ℓ : J → σ → A') : Polynomial (MvPolynomial σ A') :=
  ∑ j, Polynomial.monomial (e j) (∑ s, MvPolynomial.C (ℓ j s) * MvPolynomial.X s)
end Pack
end GlobalTheory.NormFam
namespace GlobalTheory.NormFam
end GlobalTheory.NormFam


