-- Prove2me | Definitions.hex_6a.hex_0f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransportGS
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransportGS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:25:13.462663+00:00
-- url     : https://prove2.me/theorems/6a0fedec-4312-5781-b137-979fae8c24e3
-- title:
--   Base Transport GS
-- statement:
--   Definitions and structural lemmas for Base Transport GS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransportGS.lean

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Definitions.hex_5a.hex_5b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChange
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_c0.hex_58.Thm_GroundTheory_ProfCoh_gsBaseChange_mackeyConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open IsDedekindDomain NumberField CategoryTheory MonoidalCategory
universe u
noncomputable section
attribute [local instance 2000] Rep.hV2
section ZModRes
variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
  [TopologicalSpace G'] [IsTopologicalGroup G'] (θ : G ≃ₜ* G')
def zmodRepResIso (n : ℕ) : Rep.res θ.toMulEquiv.toMonoidHom (zmodRep.{u} G' n) ≅ zmodRep.{u} G n where
  hom := Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
end ZModRes
section Mackey
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω] [IsGalois L Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
def gsMackeyEmbeddings : ∀ w : (placesOver S : Set (HeightOneSpectrum (𝓞 L))),
    Ω →ₐ[L] AlgebraicClosure ((w : HeightOneSpectrum (𝓞 L)).adicCompletion L) :=
  Equiv.piCongrLeft (fun w : (placesOver S : Set (HeightOneSpectrum (𝓞 L))) =>
      Ω →ₐ[L] AlgebraicClosure ((w : HeightOneSpectrum (𝓞 L)).adicCompletion L))
    (mackeyPlaceEquiv S hL ιs) (fun p => gsLocalEmbeddingOver hL ιs p.1 p.2.out)
omit [IsGalois L Ω] in
theorem gsMackeyEmbeddings_mackeyPlaceEquiv
    (p : MackeyIndex (gsOpenSubgroup S hL) (gsFinFamily S ιs)) :
    gsMackeyEmbeddings hL ιs (mackeyPlaceEquiv S hL ιs p) = gsLocalEmbeddingOver hL ιs p.1 p.2.out :=
  Equiv.piCongrLeft_apply_apply _ _ _ _
omit [NumberField F] [Algebra F Ω] [IsScalarTower F L Ω] [IsGalois F Ω] in

theorem gsFinFamily_apply_of_eq {ιs' : ∀ w : (placesOver S : Set (HeightOneSpectrum (𝓞 L))),
      Ω →ₐ[L] AlgebraicClosure ((w : HeightOneSpectrum (𝓞 L)).adicCompletion L)}
    {w : (placesOver S : Set (HeightOneSpectrum (𝓞 L)))}
    {ι₀ : Ω →ₐ[L] AlgebraicClosure ((w : HeightOneSpectrum (𝓞 L)).adicCompletion L)} (h : ιs' w = ι₀)
    (σ : Gal(AlgebraicClosure ((w : HeightOneSpectrum (𝓞 L)).adicCompletion L) /
      (w : HeightOneSpectrum (𝓞 L)).adicCompletion L)) :
    gsFinFamily (placesOver S) ιs' w σ = decompHomS _ (placesOver S) ι₀ σ := by
  rw [← h]
  rfl
theorem gsBaseChange_mackeyFamily_eq (p : MackeyIndex (gsOpenSubgroup S hL) (gsFinFamily S ιs))
    (σ : mackeyGroup (gsOpenSubgroup S hL) (gsFinFamily S ιs) p) :
    gsBaseChange S hL (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs) p σ) =
      gsFinFamily (placesOver S) (gsMackeyEmbeddings hL ιs) (mackeyPlaceEquiv S hL ιs p)
        (gsMackeyLocalEquiv hL ιs p.1 p.2.out σ) := by
  have h : gsBaseChange S hL (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs) p σ) =
      decompHomS ((gsLocalPlace hL ιs p.1 p.2.out).1.adicCompletion L) (placesOver S)
        (gsLocalEmbeddingOver hL ιs p.1 p.2.out) (gsMackeyLocalEquiv hL ιs p.1 p.2.out σ) :=
    gsBaseChange_mackeyConj hL ιs p.1 p.2.out σ
  exact h.trans
    (gsFinFamily_apply_of_eq (gsMackeyEmbeddings_mackeyPlaceEquiv hL ιs p) _).symm
section Compact
variable {k : Type u} [CommRing k]
def gsMackeyCompactIso {A' : Rep.{u} k (galUnramifiedOutside L Ω (placesOver S))} [IsDiscreteRep A']
    {A : Rep.{u} k (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))} [IsDiscreteRep A]
    (f : Rep.res (gsBaseChange S hL).toMulEquiv.toMonoidHom A' ≅ A) (n : ℕ) :
    compactCohomologyRes (gsFinFamily (placesOver S) (gsMackeyEmbeddings hL ιs)) A' n ≅
      compactCohomologyRes (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs)) A n :=
  compactTransportIso (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs))
    (gsFinFamily (placesOver S) (gsMackeyEmbeddings hL ιs)) (gsBaseChange S hL) (mackeyPlaceEquiv S hL ιs)
    (fun p => gsMackeyLocalEquiv hL ιs p.1 p.2.out) (gsBaseChange_mackeyFamily_eq hL ιs) f n
end Compact
section ZMod
end ZMod
end Mackey
end
end GroundTheory.ProfCoh


