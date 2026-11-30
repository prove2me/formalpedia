-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_exists_cocycle_of_vanish_68fd469c0f24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:06.48873+00:00
-- url     : https://prove2.me/submissions/5b168e3b-c3ea-4668-95c0-4506623f1ea8

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_52.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lift_cocycle_01598203e9af
import Theorems.hex_5b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0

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
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) {c : K → ℤ} {n : ℕ}
    (hZ' : KH.cechZc ι 𝓜' c (n + 1) ≤ KH.cechBc ι 𝓜' c (n + 1))
    {z'' : KH.CechC S ι M'' n} (hz'' : z'' ∈ KH.cechZc ι 𝓜'' c n) :
    ∃ z ∈ KH.cechZc ι 𝓜 c n, KH.cechMap S ι h n z = z'' := by
  obtain ⟨y, hy, w, hw, hyw, rfl⟩ := lift_cocycle hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex hz''
  obtain ⟨v, hv, hvw⟩ := hZ' hw
  obtain ⟨hz, he⟩ := adjust hg hex hy hyw hv hvw
  exact ⟨_, hz, he⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
