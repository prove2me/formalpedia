-- Prove2me | solution 1 for Formalism.L2.Ker.mem_of_forall_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:38.102164+00:00
-- url     : https://prove2.me/submissions/a87322c4-4c84-4e24-bf9d-a4f926a9e409

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (M : Submodule (𝓞 E) W) {x : W} (h : ∀ Q : HeightOneSpectrum (𝓞 E), x ∈ localization₂ Q.asIdeal M) : x ∈ M := by
  let I : Ideal (𝓞 E) :=
    { carrier := {r | r • x ∈ M}
      add_mem' := fun {r s} hr hs => by
        show (r + s) • x ∈ M
        rw [add_smul]; exact M.add_mem hr hs
      zero_mem' := by
        show (0 : 𝓞 E) • x ∈ M
        rw [zero_smul]; exact M.zero_mem
      smul_mem' := fun r s hs => by
        show (r • s) • x ∈ M
        rw [smul_eq_mul, mul_smul]; exact M.smul_mem r hs }
  by_cases hI : I = ⊤
  · have h1 : (1 : 𝓞 E) ∈ I := by rw [hI]; trivial
    have h2 : (1 : 𝓞 E) • x ∈ M := h1
    rwa [one_smul] at h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, hsx⟩ := h ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField E)⟩
    exact absurd (hIm hsx) hs
end Formalism.L2.Ker
