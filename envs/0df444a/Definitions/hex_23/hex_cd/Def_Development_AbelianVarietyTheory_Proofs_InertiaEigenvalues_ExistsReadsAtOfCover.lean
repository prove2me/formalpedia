-- Prove2me | Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:47:57.495544+00:00
-- url     : https://prove2.me/theorems/23cd2a30-9b8f-53ce-b7b9-0d9c188e6329
-- title:
--   Exists Reads At Of Cover
-- statement:
--   Definitions and structural lemmas for Exists Reads At Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
theorem exists_star_int (hG : IsGalois ℚ ↥D.LL0) (x : 𝓞 ↥D.LL0) :
    ∃ y : 𝓞 ↥D.LL0, ((y : ↥D.LL0) : D.what₂.LL) = star ((x : ↥D.LL0) : D.what₂.LL) := by
  let s : D.what₂.LL →ₐ[ℚ] D.what₂.LL := (starRingEnd D.what₂.LL).toRatAlgHom
  have h1 : star ((x : ↥D.LL0) : D.what₂.LL) ∈ D.LL0 :=
    (IntermediateField.normal_iff_forall_map_le.1 hG.to_normal s) ⟨_, (x : ↥D.LL0).2, rfl⟩
  have h2 : IsIntegral ℤ (star ((x : ↥D.LL0) : D.what₂.LL)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) ((starRingEnd D.what₂.LL).comp (algebraMap ↥D.LL0 D.what₂.LL))
      (RingHom.ext_int _ _) (RingOfIntegers.isIntegral_coe x)
  exact ⟨⟨⟨_, h1⟩, (isIntegral_algebraMap_iff (algebraMap ↥D.LL0 D.what₂.LL).injective).1 h2⟩, rfl⟩
theorem exists_star (hG : IsGalois ℚ ↥D.LL0) (x : ↥D.LL0) : ∃ y : ↥D.LL0, (y : D.what₂.LL) = star (x : D.what₂.LL) :=
  ⟨⟨_, (IntermediateField.normal_iff_forall_map_le.1 hG.to_normal (starRingEnd D.what₂.LL).toRatAlgHom)
    ⟨_, x.2, rfl⟩⟩, rfl⟩
def OverOne (w w' : D.what₂.places.Pl) : Prop :=
  ∀ x : 𝓞 ↥D.LL0, 0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL) ↔
    0 < D.what₂.places.val w' ((x : ↥D.LL0) : D.what₂.LL)
def OverOnePair (w w' : D.what₂.places.Pl) : Prop := OverOne D w w' ∨ OverOne D (D.what₂.places.conj w) w'
variable {D}
theorem OverOne.conj (hG : IsGalois ℚ ↥D.LL0) {w w' : D.what₂.places.Pl} (h : OverOne D w w') :
    OverOne D (D.what₂.places.conj w) (D.what₂.places.conj w') := fun x => by
  obtain ⟨y, hy⟩ := exists_star_int D hG x
  rw [D.conj_val, D.conj_val, ← hy]
  exact h y
theorem OverOnePair.symm (hG : IsGalois ℚ ↥D.LL0) {w w' : D.what₂.places.Pl} (h : OverOnePair D w w') :
    OverOnePair D w' w := by
  rcases h with h | h
  · exact Or.inl fun x => (h x).symm
  · have h1 := h.conj hG
    rw [D.what₂.places.conj_conj] at h1
    exact Or.inr fun x => (h1 x).symm
def sideEmb (i : D.ntw.Tw) (b : Bool) : ↥D.LL0 →+* FractionRing (D.ntw.O0 i) :=
  if b then D.ntw.emb0 i else D.ntw.emb0b i
def ReadsAt (i : D.ntw.Tw) (b : Bool) (w : D.what₂.places.Pl) : Prop :=
  ∀ x : 𝓞 ↥D.LL0, (∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = sideEmb i b (x : ↥D.LL0)) ↔
    0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL)
theorem sideEmb_not (i : D.ntw.Tw) (b : Bool) {x y : ↥D.LL0} (h : (y : D.what₂.LL) = star (x : D.what₂.LL)) :
    sideEmb i (!b) x = sideEmb i b y := by
  cases b
  · exact (D.ntw.restX_coefficientEmbedding_conj i y x (by rw [h, star_star])).symm
  · exact D.ntw.restX_coefficientEmbedding_conj i x y h
theorem ReadsAt.conj (hG : IsGalois ℚ ↥D.LL0) {i : D.ntw.Tw} {b : Bool} {w : D.what₂.places.Pl} (h : ReadsAt i b w) :
    ReadsAt i (!b) (D.what₂.places.conj w) := fun x => by
  obtain ⟨y, hy⟩ := exists_star_int D hG x
  rw [sideEmb_not i b hy, D.conj_val, ← hy]
  exact h y
def below (w : D.what₂.places.Pl) : HeightOneSpectrum (𝓞 ↥D.LL0) := (D.plEq w).under (𝓞 ↥D.LL0)
structure Reading (i : D.ntw.Tw) (k : ℕ) (b : Bool) (w : D.what₂.places.Pl) : Type 1 where
  Oe : Type
  [cr : CommRing Oe]
  [dom : IsDomain Oe]
  [dvr : IsDiscreteValuationRing Oe]
  [alg : Algebra (D.ntw.Ok i k) Oe]
  inj : Function.Injective (algebraMap (D.ntw.Ok i k) Oe)
  fin : Module.Finite (D.ntw.Ok i k) Oe
  loc : IsLocalHom (algebraMap (D.ntw.Ok i k) Oe)
  emb : D.what₂.LL →+* FractionRing Oe
  emb_w : ∀ x : D.what₂.LL, 0 ≤ D.what₂.places.val w x ↔ emb x ∈ (algebraMap Oe (FractionRing Oe)).range
  emb_side : ∀ (x : ↥D.LL0) (y z : D.ntw.O0 i),
    sideEmb i b x * algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) z =
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y →
    emb (x : D.what₂.LL) * algebraMap Oe (FractionRing Oe) (algebraMap (D.ntw.Ok i k) Oe (BlochKatoReduction.Gen.phiK D.ntw i k z)) =
      algebraMap Oe (FractionRing Oe) (algebraMap (D.ntw.Ok i k) Oe (BlochKatoReduction.Gen.phiK D.ntw i k y))
attribute [instance] Reading.cr Reading.dom Reading.dvr Reading.alg
def Reading.conj (hG : IsGalois ℚ ↥D.LL0) {i : D.ntw.Tw} {k : ℕ} {b : Bool} {w : D.what₂.places.Pl} (ρ : Reading i k b w) :
    Reading i k (!b) (D.what₂.places.conj w) where
  Oe := ρ.Oe
  inj := ρ.inj
  fin := ρ.fin
  loc := ρ.loc
  emb := ρ.emb.comp (starRingEnd D.what₂.LL)
  emb_w x := by rw [D.conj_val]; exact ρ.emb_w _
  emb_side x y z h := by
    obtain ⟨x', hx'⟩ := exists_star D hG x
    rw [sideEmb_not i b hx'] at h
    have h1 := ρ.emb_side x' y z h
    rw [hx'] at h1
    exact h1
end GlobalTheory.TwistChoice
end


