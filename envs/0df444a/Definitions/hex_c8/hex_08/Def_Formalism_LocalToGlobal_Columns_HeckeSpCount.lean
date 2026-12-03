-- Prove2me | Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
-- name    : Formalism_LocalToGlobal_Columns_HeckeSpCount
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:00:13.358369+00:00
-- url     : https://prove2.me/theorems/c80879af-730e-53f7-8541-b254a552e966
-- title:
--   Hecke Sp Count
-- statement:
--   Definitions and structural lemmas for Hecke Sp Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSpCount.lean

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section GaussProd
end GaussProd
section Subspaces
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
def hcntFibre (i : ℕ) (U : Submodule K V) (hU : finrank K U = i) :
    {s : {s : Fin i → V // LinearIndependent K s} // Submodule.span K (Set.range s.1) = U} ≃
      {t : Fin i → U // LinearIndependent K t} where
  toFun s := ⟨fun j => ⟨s.1.1 j, by
      have h : s.1.1 j ∈ Submodule.span K (Set.range s.1.1) := Submodule.subset_span ⟨j, rfl⟩
      rwa [s.2] at h⟩,
    LinearIndependent.of_comp U.subtype s.1.2⟩
  invFun t := ⟨⟨fun j => (t.1 j : V), t.2.map' U.subtype (Submodule.ker_subtype _)⟩, by
    have : FiniteDimensional K U := Module.Finite.of_finite
    have h1 := t.2.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hU])
    have h2 : (Set.range fun j => (t.1 j : V)) = U.subtype '' Set.range t.1 := by
      rw [← Set.range_comp]; rfl
    change Submodule.span K (Set.range fun j => (t.1 j : V)) = U
    rw [h2, ← Submodule.map_span, h1, Submodule.map_top, Submodule.range_subtype]⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Subspaces
section RedLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end RedLat
section Transfer
def quotMapSurj {R N V : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    (ρ : N →ₗ[R] V) (hρ : Function.Surjective ρ) (B : Submodule R N) (hB : LinearMap.ker ρ ≤ B) :
    (N ⧸ B) ≃ₗ[R] (V ⧸ B.map ρ) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, sup_eq_left.2 hB])).trans
    (((B.map ρ).mkQ ∘ₗ ρ).quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hρ))
end Transfer
section CardNbr
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end CardNbr
section FamCount
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
variable (K) (E) (n) (ST) (SG)
def trivSys (S0 : Set (HeightOneSpectrum (𝓞 E))) : LevOff ST SG S0 × ℕ → K :=
  fun y => (gaussBin (SplitOff.q y.1) n y.2 : K)
end FamCount
end Formalism.L2.Col


