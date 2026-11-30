-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompare.full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:36.201175+00:00
-- url     : https://prove2.me/submissions/381bf19c-02f1-45e9-b0e3-37db0b673eb2

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_29.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompare
import Theorems.hex_11.hex_27.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_half
import Theorems.hex_93.hex_78.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_of_inj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompare
variable {k : Type} [Field k] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace PositivityTheory.Xgn.TorusUniformizationCompare
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : ∀ (A : Type) [CommRing A], (k →+* A) → (Multiplicative X →* A) → (Multiplicative Y →* A) → Prop)
    (hex : ∀ (A : Type) [CommRing A] (g : k →+* A) θ, ∃ θ', P A g θ θ')
    (hun : ∀ (A : Type) [CommRing A] (g : k →+* A) θ θ' θ'', P A g θ θ' → P A g θ θ'' → θ' = θ'')
    (hex' : ∀ (A : Type) [CommRing A] (g : k →+* A) θ', ∃ θ, P A g θ θ')
    (hun' : ∀ (A : Type) [CommRing A] (g : k →+* A) θ θ' θ'', P A g θ' θ → P A g θ'' θ → θ' = θ'')
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (g : k →+* A) (h : A →+* B) θ θ', P A g θ θ' →
      P B (h.comp g) ((h : A →* B).comp θ) ((h : A →* B).comp θ'))
    (h1 : P k (RingHom.id k) 1 1) :
    ∃ e : Y ≃+ X, ∀ (A : Type) [CommRing A] (g : k →+* A) θ,
      P A g θ (θ.comp (AddMonoidHom.toMultiplicative e.toAddMonoidHom)) := by
  obtain ⟨φ, hφ⟩ := half P hex hun hnat h1
  obtain ⟨φ', hφ'⟩ := half (fun A _ g θ' θ => P A g θ θ') hex' hun'
    (fun A B _ _ g h θ θ' H => hnat A B g h θ' θ H) h1
  have a1 : ∀ a, φ (φ' a) = a := by
    intro a
    have h := hun' _ (algebraMap k _) _ _ _ (hφ' _ _ _) (hφ _ _ (AddMonoidAlgebra.of k X))
    exact of_inj (k := k) (congrArg (fun f : Multiplicative X →* AddMonoidAlgebra k X =>
      f (Multiplicative.ofAdd a)) h)
  have a2 : ∀ a, φ' (φ a) = a := by
    intro a
    have h := hun _ (algebraMap k _) _ _ _ (hφ _ _ _) (hφ' _ _ (AddMonoidAlgebra.of k Y))
    exact of_inj (k := k) (congrArg (fun f : Multiplicative Y →* AddMonoidAlgebra k Y =>
      f (Multiplicative.ofAdd a)) h)
  exact ⟨{ toFun := φ, invFun := φ', left_inv := a2, right_inv := a1, map_add' := φ.map_add }, hφ⟩
end PositivityTheory.Xgn.TorusUniformizationCompare
