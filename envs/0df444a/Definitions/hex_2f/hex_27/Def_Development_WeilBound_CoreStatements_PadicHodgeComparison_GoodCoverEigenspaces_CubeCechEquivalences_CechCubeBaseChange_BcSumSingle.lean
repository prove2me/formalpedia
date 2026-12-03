-- Prove2me | Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:33.710913+00:00
-- url     : https://prove2.me/theorems/2f27f699-2c7a-540a-9efd-9b4bca1fbc41
-- title:
--   Bc Sum Single
-- statement:
--   Definitions and structural lemmas for Bc Sum Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CechCubeBaseChange/BcSumSingle.lean

import Mathlib
import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
section Alg
variable {k k' : Type} [CommRing k] [CommRing k'] [Algebra k k'] {J : Type} (e : Module.Basis J k k')
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k' N]
def bcSum (ψ : M →ₛₗ[algebraMap k k'] N) : (J →₀ M) →+ N :=
  Finsupp.liftAddHom fun j ↦ (DistribSMul.toAddMonoidHom N (e j)).comp ψ.toAddMonoidHom
def IsBC (ψ : M →ₛₗ[algebraMap k k'] N) : Prop := Function.Bijective (bcSum e ψ)
end Alg
def semiSl {R R' B B' : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] [Algebra R B]
    [Algebra R' B'] {σ : R →+* R'} {α : B →+* B'} (h : SemiHom σ α) : B →ₛₗ[σ] B' where
  toFun := α
  map_add' := map_add α
  map_smul' := h
def P_basis : Prop :=
  ∀ (k k' : Type) [CommRing k] [CommRing k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (M N : Type) [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k' N]
    (ψ : M →ₛₗ[algebraMap k k'] N), IsBC e ψ → ∀ (I : Type) (c : Module.Basis I k M),
      ∃ c' : Module.Basis I k' N, ∀ i, c' i = ψ (c i)
def P_equiv : Prop :=
  ∀ (k k' : Type) [CommRing k] [CommRing k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (M N M₀ N₀ : Type) [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k' N]
    [AddCommGroup M₀] [Module k M₀] [AddCommGroup N₀] [Module k' N₀]
    (ψ : M →ₛₗ[algebraMap k k'] N) (E : M₀ ≃ₗ[k] M) (E' : N ≃ₗ[k'] N₀)
    (ψ₀ : M₀ →ₛₗ[algebraMap k k'] N₀), (∀ x, ψ₀ x = E' (ψ (E x))) → IsBC e ψ → IsBC e ψ₀
def P_cube : Prop :=
  ∀ (k k' : Type) [CommRing k] [CommRing k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (ι : Type) [LinearOrder ι] [Finite ι] (A : Cube.{0} ι k) (B : Cube.{0} ι k')
    (ψ : Cube.SemiHom (algebraMap k k') A B), (∀ s : Finset ι, s.Nonempty → IsBC e (ψ.app s)) →
      ∀ p : ℕ, IsBC e (ψ.homology p)
def P_forms : Prop :=
  ∀ (k k' : Type) [CommRing k] [CommRing k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (B B' : Type) [CommRing B] [CommRing B'] [Algebra k B] [Algebra k' B'] (α : B →+* B')
    (hα : SemiHom (algebraMap k k') α), IsBC e (semiSl hα) → ∀ j : ℕ, IsBC e (hα.mOm j)
def P_sections : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (X X' : Scheme.{0}) (s : X ⟶ Sp k) (s' : X' ⟶ Sp k') (g : X' ⟶ X)
    (h : IsPullback g s' s (spMap (algebraMap k k'))) (V : X.Opens), IsAffineOpen V →
      IsBC e (semiSl (semiHom_appSecS h.w V))
def P_affine : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] (φ : k →+* k') (X X' : Scheme.{0}) (s : X ⟶ Sp k)
    (s' : X' ⟶ Sp k') (g : X' ⟶ X), IsPullback g s' s (spMap φ) → IsAffineHom g
def P_cover : Prop :=
  ∀ (k : Type) [Field k] (X : Scheme.{0}) (s : X ⟶ Sp k) [IsProper s],
    ∃ (n : ℕ) (U : Fin n → X.Opens), ⨆ i, U i = ⊤ ∧
      ∀ S : Finset (Fin n), S.Nonempty → IsAffineOpen (⨅ i ∈ S, U i)
def P_omega : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] [Algebra k k'] (J : Type) (e : Module.Basis J k k')
    (X X' : Scheme.{0}) (s : X ⟶ Sp k) (s' : X' ⟶ Sp k') (g : X' ⟶ X)
    (h : IsPullback g s' s (spMap (algebraMap k k'))) (a : ℕ) (V : X.Opens), IsAffineOpen V →
      letI := algΓ s; letI := algΓ s'
      IsBC e (sectionsOn.mapOver (appTop_algebraMapS h.w) (omegaPullS h.w a) V)
def P_cech : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] [Algebra k k'] (X X' : Scheme.{0}) (s : X ⟶ Sp k)
    (s' : X' ⟶ Sp k') (g : X' ⟶ X) (hg : g ≫ s = s' ≫ spMap (algebraMap k k')) (a b : ℕ)
    [(Omega s a).IsQuasicoherent] [(Omega s' a).IsQuasicoherent] (n : ℕ) (U : Fin n → X.Opens)
    (hc : ⨆ i, U i = ⊤) (hU : ∀ S : Finset (Fin n), S.Nonempty → IsAffineOpen (⨅ i ∈ S, U i))
    (hc' : ⨆ i, g ⁻¹ᵁ U i = ⊤) (hU' : ∀ S : Finset (Fin n), S.Nonempty → IsAffineOpen (⨅ i ∈ S, g ⁻¹ᵁ U i)),
    letI := algΓ s; letI := algΓ s'
    ∀ y : cechH k (Omega s a) ⊤ U b,
      hodgePullS hg a b (cechHEquivCoh k hc hU (Omega s a) b y) =
        cechHEquivCoh k' hc' hU' (Omega s' a) b
          ((cechCubeMapOver ⊤ U (appTop_algebraMapS hg) (omegaPullS hg a)).homology b y)
end PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
end


