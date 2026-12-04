-- Prove2me | solution 1 for Formalism.L2.Ker.lf_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:38.509992+00:00
-- url     : https://prove2.me/submissions/eed7d9e1-8806-4297-b26c-5f3cbd2053ae

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (N' : Submodule (𝓞 E) (Sp E b)) (x : HomE E a b) (T : Finset (Sp E a))
    (h : ∀ y ∈ T, x y ∈ localization₂ P.asIdeal N') : ∃ u ∈ P.asIdeal.primeCompl, ∀ y ∈ T, u • x y ∈ N' := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert y₀ T _ ih =>
    obtain ⟨u, hu, hT⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨v, hv, hy₀⟩ := h y₀ (Finset.mem_insert_self _ _)
    refine ⟨v * u, Submonoid.mul_mem _ hv hu, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_comm, mul_smul]; exact N'.smul_mem u hy₀
    · rw [mul_smul]; exact N'.smul_mem v (hT y hy)
end Formalism.L2.Ker
