-- Prove2me | Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:25.438132+00:00
-- url     : https://prove2.me/theorems/22b55b16-3c52-55d1-8bb8-47ac3c4d5614
-- title:
--   PKHCech SES
-- statement:
--   Definitions and structural lemmas for PKHCech SES, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Theorems.hex_95.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechMapDeg_full_9d784ee30066
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9
import Theorems.hex_57.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechD_cechMap_6ce5ab914b62
import Theorems.hex_39.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechMap_mem_cechZc_724219545959

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
section General
variable {M N : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N]
  [IsScalarTower S (MRingOver S ι) N]
theorem cechMap_mem_cechBc {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N}
    {f : M →ₗ[MRingOver S ι] N} (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) {c : K → ℤ} :
    ∀ {n : ℕ} {z : KH.CechC S ι M n}, z ∈ KH.cechBc ι 𝓜 c n → KH.cechMap S ι f n z ∈ KH.cechBc ι 𝓝 c n
  | 0, z, hz => by
    have hz0 : z = 0 := (Submodule.mem_bot S).mp hz
    rw [hz0, map_zero]
    exact zero_mem _
  | n + 1, _, ⟨y, hy, rfl⟩ =>
    ⟨KH.cechMap S ι f n y, (KHCechMapDeg.full S K ι M N 𝓜 𝓝 f c n hf).1 y hy, KHTheoremS.cechD_cechMap f n y⟩
def zMap {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N} (f : M →ₗ[MRingOver S ι] N)
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (c : K → ℤ) (n : ℕ) :
    KH.cechZc ι 𝓜 c n →ₗ[S] KH.cechZc ι 𝓝 c n :=
  LinearMap.codRestrict (KH.cechZc ι 𝓝 c n)
    (((KH.cechMap S ι f n).restrictScalars S).comp (KH.cechZc ι 𝓜 c n).subtype)
    (fun z => KHTheoremS.cechMap_mem_cechZc hf z.2)
def hMap {𝓜 : (K → ℤ) → Submodule S M} {𝓝 : (K → ℤ) → Submodule S N} (f : M →ₗ[MRingOver S ι] N)
    (hf : KH.IsMGradedMap S ι 𝓜 𝓝 f) (c : K → ℤ) (n : ℕ) :
    KH.cechHc ι 𝓜 c n →ₗ[S] KH.cechHc ι 𝓝 c n :=
  Submodule.mapQ _ _ (zMap f hf c n) (fun _ hz => cechMap_mem_cechBc hf hz)
end General
section SES
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}
def pairs (g : M' →ₗ[MRingOver S ι] M) (𝓜 : (K → ℤ) → Submodule S M) (𝓜' : (K → ℤ) → Submodule S M')
    (c : K → ℤ) (n : ℕ) : Submodule S (KH.CechC S ι M n × KH.CechC S ι M' (n + 1)) where
  carrier := {p | p.1 ∈ KH.cechCc ι 𝓜 c n ∧ p.2 ∈ KH.cechZc ι 𝓜' c (n + 1) ∧
    KH.cechD S ι M n p.1 = KH.cechMap S ι g (n + 1) p.2}
  add_mem' := fun {p q} hp hq => ⟨add_mem hp.1 hq.1, add_mem hp.2.1 hq.2.1, by
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, hp.2.2, hq.2.2]⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]⟩
  smul_mem' := fun s p hp => ⟨Submodule.smul_mem _ s hp.1, Submodule.smul_mem _ s hp.2.1, by
    rw [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hp.2.2]⟩
end SES
end KHCechSES
end
end GroundTheory.Heights₂.Heights.Kleiman


