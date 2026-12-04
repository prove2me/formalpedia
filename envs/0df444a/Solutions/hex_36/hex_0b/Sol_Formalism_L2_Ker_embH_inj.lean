-- Prove2me | solution 1 for Formalism.L2.Ker.embH_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:51.320948+00:00
-- url     : https://prove2.me/submissions/b373bfb2-3b78-4e3c-8090-0d9533e7c79b

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution [Nonempty ι] (emb : ι → E →+* ℂ) {δ : ℂ} (hδ : δ ≠ 0) : Function.Injective (embH emb δ : HomE E a b → VV ι a b) := by
  intro x y h
  obtain ⟨τ⟩ := ‹Nonempty ι›
  apply LinearMap.pi_ext'
  intro j
  apply LinearMap.ext_ring
  funext i
  have h1 := congrFun (congrFun (congrFun h τ) i) j
  have h2 : δ * emb τ (x (Pi.single j 1) i) = δ * emb τ (y (Pi.single j 1) i) := h1
  exact (emb τ).injective (mul_left_cancel₀ hδ h2)
end Formalism.L2.Ker
