-- Prove2me | solution 1 for Formalism.L2.Ker.homAt_le_locP_perO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:31:06.93917+00:00
-- url     : https://prove2.me/submissions/d4669d22-9f89-4979-acde-f901aba5f6bd

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_3c.hex_62.Thm_Formalism_L2_Ker_lf_common
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ea.hex_ad.Thm_P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9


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
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) (AA0 : Submodule (𝓞 E) E) (N : Submodule (𝓞 E) (Sp E a))
    (N' : Submodule (𝓞 E) (Sp E b)) (hN : N.FG) {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ S)
    (hAA : localization₂ P.asIdeal AA0 = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) {x : HomE E a b} (hx : x ∈ homAt S N N') :
    x ∈ localization₂ P.asIdeal (perO AA0 N N') := by
  obtain ⟨T, hT⟩ := hN
  obtain ⟨u, hu, huT⟩ := lf_common P N' x T fun y hy =>
    hx P hP y (le_locP' N P (hT ▸ Submodule.subset_span (Finset.mem_coe.2 hy)))
  have hux : u • x ∈ homO N N' := by
    intro y hy
    rw [← hT] at hy
    show (u • x) y ∈ N'
    induction hy using Submodule.span_induction with
    | mem y hy => rw [LinearMap.smul_apply]; exact huT y (Finset.mem_coe.1 hy)
    | zero => rw [map_zero]; exact N'.zero_mem
    | add y y' _ _ h1 h2 => rw [map_add]; exact N'.add_mem h1 h2
    | smul r y _ h1 =>
      have e : (u • x) (r • y) = r • (u • x) y := by
        rw [← algebraMap_smul E r y, map_smul, algebraMap_smul]
      rw [e]; exact N'.smul_mem r h1
  have h1 : (1 : E) ∈ localization₂ P.asIdeal AA0 := by
    rw [hAA]; exact le_locP' _ P (Submodule.mem_one.2 ⟨1, map_one _⟩)
  obtain ⟨v, hv, hv1⟩ := h1
  refine ⟨v * u, Submonoid.mul_mem _ hv hu, ?_⟩
  refine Submodule.subset_span ⟨v • (1 : E), hv1, u • x, hux, ?_⟩
  rw [smul_assoc, one_smul, mul_smul]
end Formalism.L2.Ker
