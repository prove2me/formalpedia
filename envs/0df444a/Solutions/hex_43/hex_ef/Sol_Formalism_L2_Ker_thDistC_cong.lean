-- Prove2me | solution 1 for Formalism.L2.Ker.thDistC_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:52:59.380329+00:00
-- url     : https://prove2.me/submissions/89a6db08-00f0-44c5-a7af-90264f86d0a1

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_60.hex_e7.Thm_Formalism_L2_Ker_isLift_congr
import Theorems.hex_7c.hex_11.Thm_Formalism_L2_Ker_mem_divLat_congr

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
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E)))
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
variable (D : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB)
    (c : ℕ) (x x' : HomE X.E a b) (h : x - x' ∈ mulLat c (homAt Sall N N')) :
    thDistC A Sall SB D sel mU mI lam lam' n N fr N' fr' c x = thDistC A Sall SB D sel mU mI lam lam' n N fr N' fr' c x' := by
  have h1 : A.thInd Sall N N' c x = A.thInd Sall N N' c x' := by
    unfold Amb.thInd Amb.liftW
    rw [isLift_congr A Sall N N' c x x' h]
  have h2 : (c ∣ D ∧ x ∈ divLat D (homAt Sall N N')) = (c ∣ D ∧ x' ∈ divLat D (homAt Sall N N')) := by
    rw [mem_divLat_congr D c _ h]
  unfold thDistC Amb.jetK
  by_cases hx : c ∣ D ∧ x ∈ divLat D (homAt Sall N N')
  · rw [if_pos hx, if_pos (h2 ▸ hx), h1]
  · rw [if_neg hx, if_neg (h2 ▸ hx)]
end Formalism.L2.Ker
