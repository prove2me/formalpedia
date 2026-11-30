-- Prove2me | solution 1 for GlobalTheory.TypeOrthogonality.proj_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:04:03.040192+00:00
-- url     : https://prove2.me/submissions/40485cb3-717b-487b-84e2-d5f252050b43

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_TypeOrthogonality_exists_proj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : Representation ℂ (GQ L n) W) (B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ)
variable {ρ B}
namespace GlobalTheory.TypeOrthogonality
theorem _root_.solution (hB : Good ρ B) (hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}))
    {U : Submodule ℂ (GAf L n → W)} (hU : NG.IsSubrep ρ U) {N : ℕ} (hN : 0 < N) (u : GAf L n → W) :
    ∃ p ∈ U ⊓ fixN L n W N, ∀ w ∈ U ⊓ fixN L n W N, B (u - p) w = 0 := by
  have hle : U ⊓ fixN L n W N ≤ Submodule.span ℂ
      {f | f ∈ NG.AFall L n ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g} :=
    fun f hf => Submodule.subset_span ⟨hU.le hf.1, hf.2⟩
  haveI := hfin N hN
  haveI : FiniteDimensional ℂ ↥(U ⊓ fixN L n W N) := Submodule.finiteDimensional_of_le hle
  exact exists_proj B (U ⊓ fixN L n W N) (fun x (hx : x ∈ U ⊓ fixN L n W N) y (hy : y ∈ U ⊓ fixN L n W N) => (hB x (hU.le hx.1) y (hU.le hy.1)).1)
    (fun x (hx : x ∈ U ⊓ fixN L n W N) h => (hB x (hU.le hx.1) x (hU.le hx.1)).2.1 h) u
end GlobalTheory.TypeOrthogonality
