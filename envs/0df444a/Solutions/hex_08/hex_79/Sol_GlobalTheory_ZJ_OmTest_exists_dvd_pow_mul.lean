-- Prove2me | solution 1 for GlobalTheory.ZJ.OmTest.exists_dvd_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:27.488059+00:00
-- url     : https://prove2.me/submissions/cbf05d06-a45e-4c36-bbe0-40a88b2609b3

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
namespace GlobalTheory.ZJ.OmTest
theorem _root_.solution {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W) (π a b : Γ(X, W))
    (h : ∀ z ∈ X.basicOpen π, gs (𝟙 X) z W b ∣ gs (𝟙 X) z W a) : ∃ n : ℕ, b ∣ π ^ n * a := by
  let I : Ideal Γ(X, W) := (Ideal.span {b}).colon {a}
  have : π ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hI, hP⟩
    by_contra hπ
    let y : PrimeSpectrum Γ(X, W) := ⟨P, hP⟩
    have hy : hW.fromSpec y ∈ X.basicOpen π := by
      have : y ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen π := by
        rw [hW.fromSpec_preimage_basicOpen]
        exact hπ
      exact this
    have hy' : hW.fromSpec y ∈ W := X.basicOpen_le _ hy
    have hd := h _ hy
    rw [gs_eq (𝟙 X) (hW.fromSpec y) W hy', gs_eq (𝟙 X) (hW.fromSpec y) W hy'] at hd
    have hl := hW.isLocalization_stalk' y hy'
    letI : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) := (X.presheaf.germ W _ hy').hom.toAlgebra
    have hl' : IsLocalization.AtPrime (X.presheaf.stalk (hW.fromSpec y)) P := hl
    have hm : algebraMap Γ(X, W) (X.presheaf.stalk (hW.fromSpec y)) a ∈
        (Ideal.span {b}).map (algebraMap Γ(X, W) (X.presheaf.stalk (hW.fromSpec y))) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      exact hd
    obtain ⟨c, hc, hca⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ _ _).1 hm
    exact hc (hI (Submodule.mem_colon_singleton.2 hca))
  obtain ⟨n, hn⟩ := this
  exact ⟨n, Ideal.mem_span_singleton.1 (Submodule.mem_colon_singleton.1 hn)⟩
end GlobalTheory.ZJ.OmTest
