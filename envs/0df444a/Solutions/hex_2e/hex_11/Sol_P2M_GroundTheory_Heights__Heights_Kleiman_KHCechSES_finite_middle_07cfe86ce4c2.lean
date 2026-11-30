-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_middle_07cfe86ce4c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:12.389259+00:00
-- url     : https://prove2.me/submissions/71d8076e-2049-4d7e-bfab-167efcd1cc8b

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_a6.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
import Theorems.hex_4e.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45
import Theorems.hex_a2.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_sub_mem_cechBc_2a5be77ee7b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hinj : Function.Injective g)
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) (hS : IsNoetherianRing S)
    (c : K → ℤ) (n : ℕ) (hF' : Module.Finite S (KH.cechHc ι 𝓜' c n))
    (hF'' : Module.Finite S (KH.cechHc ι 𝓜'' c n)) : Module.Finite S (KH.cechHc ι 𝓜 c n) := by
  refine finite_of_ker_le LinearMap.id Function.surjective_id (hMap h hh c n)
    (LinearMap.range (hMap g hg c n)) ?_ ?_
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨z', hz', hzz⟩ :=
      exists_sub_mem_cechBc hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex z.2 hx
    refine ⟨Submodule.Quotient.mk ⟨z', hz'⟩, ?_⟩
    rw [hMap_mk, LinearMap.id_apply, Submodule.Quotient.eq]
    have := neg_mem hzz
    rw [neg_sub] at this
    exact this
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
