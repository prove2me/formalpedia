-- Prove2me | solution 1 for Formalism.L2.Col.split_inf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:32:48.794567+00:00
-- url     : https://prove2.me/submissions/0770cf76-7c0b-47ef-8d5a-1f74e6e209ab

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} (hne : conjPrime₂ P ≠ P) {N M e : Submodule (𝓞 E) (Sp E n)}
    (h1 : P.asIdeal • M ≤ e) (h2 : (conjPrime₂ P).asIdeal • N ≤ e) : M ⊓ N ≤ e := by
  have hne' : P.asIdeal ≠ (conjPrime₂ P).asIdeal := fun h => hne (HeightOneSpectrum.ext h.symm)
  have htop := Ideal.IsMaximal.coprime_of_ne P.isMaximal (conjPrime₂ P).isMaximal hne'
  have h1mem : (1 : 𝓞 E) ∈ P.asIdeal ⊔ (conjPrime₂ P).asIdeal := by rw [htop]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1mem
  intro x hx
  have hx' : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
  rw [hx']
  exact e.add_mem (h1 (Submodule.smul_mem_smul ha hx.1)) (h2 (Submodule.smul_mem_smul hb hx.2))
end Formalism.L2.Col
