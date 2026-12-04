-- Prove2me | Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:49:57.643136+00:00
-- url     : https://prove2.me/theorems/b0d80bc4-adf2-5e00-b28c-f172c50caf43
-- title:
--   Main Theorem Reduction
-- statement:
--   Definitions and structural lemmas for Main Theorem Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremReduction.lean

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Theorems.hex_e4.hex_95.Thm_GroundTheory_Global_Elliptic_residue_apply_of_isArithFrobAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
noncomputable section
open IsLocalRing WeierstrassCurve GroundTheory.Arith.Abelian
section VariableChange
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  (C : VariableChange 𝒪) [W.IsElliptic] [DecidableEq K]
end VariableChange
section Frobenius
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField 𝒪) p] {g : 𝒪 →+* 𝒪}
variable [IsLocalHom g]
theorem residueField_map_eq_frobenius (hg : ∀ x, residue 𝒪 (g x) = residue 𝒪 x ^ p) :
    ResidueField.map g = frobenius (ResidueField 𝒪) p := by
  ext y
  obtain ⟨x, rfl⟩ := residue_surjective y
  rw [ResidueField.map_residue, hg, frobenius_def]
theorem map_residue_eq_frobeniusTwist (hg : ∀ x, residue 𝒪 (g x) = residue 𝒪 x ^ p) :
    (W.map (residue 𝒪)).map (frobenius (ResidueField 𝒪) p) = (W.map g).map (residue 𝒪) := by
  rw [← residueField_map_eq_frobenius p hg]
  exact map_curveRed_eq W
variable [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)] {G : K →+* K}
  (hG : G.comp (algebraMap 𝒪 K) = (algebraMap 𝒪 K).comp g)
end Frobenius
section NumberField
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  (𝔓 : HeightOneSpectrum (𝓞 L)) {τ : L ≃ₐ[K] L} (hτ : IsArithFrobAt (𝓞 K) τ 𝔓.asIdeal)
include hτ in
theorem mem_localizationAt_of_isArithFrobAt {x : L} (hx : x ∈ localizationAt L 𝔓) :
    τ x ∈ localizationAt L 𝔓 :=
  (Elliptic.residue_apply_of_isArithFrobAt 𝔓 hτ hx).1
def localizationAtRingHom : localizationAt L 𝔓 →+* localizationAt L 𝔓 :=
  ((τ : L →+* L).comp (localizationAt L 𝔓).val.toRingHom).codRestrict (localizationAt L 𝔓).toSubsemiring
    fun x ↦ mem_localizationAt_of_isArithFrobAt 𝔓 hτ x.2
theorem comp_algebraMap_localizationAtRingHom :
    (τ : L →+* L).comp (algebraMap (localizationAt L 𝔓) L) =
      (algebraMap (localizationAt L 𝔓) L).comp (localizationAtRingHom 𝔓 hτ) :=
  rfl
theorem residue_localizationAtRingHom (x : localizationAt L 𝔓) :
    residue (localizationAt L 𝔓) (localizationAtRingHom 𝔓 hτ x) =
      residue (localizationAt L 𝔓) x ^ Nat.card (𝓞 K ⧸ 𝔓.asIdeal.under (𝓞 K)) := by
  obtain ⟨h, e⟩ := Elliptic.residue_apply_of_isArithFrobAt 𝔓 hτ x.2
  exact e
theorem residue_localizationAtRingHom_of_absNorm [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    [𝔓.asIdeal.LiesOver 𝔭.asIdeal] (x : localizationAt L 𝔓) :
    residue (localizationAt L 𝔓) (localizationAtRingHom 𝔓 hτ x) =
      residue (localizationAt L 𝔓) x ^ Ideal.absNorm 𝔭.asIdeal := by
  rw [residue_localizationAtRingHom]
  congr 1
  rw [← Ideal.LiesOver.over (P := 𝔓.asIdeal) (p := 𝔭.asIdeal), Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
instance : IsLocalHom (localizationAtRingHom 𝔓 hτ) := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [← residue_ne_zero_iff_isUnit] at hx ⊢
  rw [residue_localizationAtRingHom] at hx
  exact fun h ↦ hx (by rw [h, zero_pow hτ.card_pos.ne'])
end NumberField
end
end GroundTheory.Global


