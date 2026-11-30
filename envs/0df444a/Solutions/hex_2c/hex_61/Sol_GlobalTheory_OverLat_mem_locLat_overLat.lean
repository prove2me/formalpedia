-- Prove2me | solution 1 for GlobalTheory.OverLat.mem_locLat_overLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:56.94024+00:00
-- url     : https://prove2.me/submissions/78e333f0-01eb-4672-a11d-f53d044cae56

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Theorems.hex_af.hex_7d.Thm_GlobalTheory_OverLat_loc_mem
import Theorems.hex_1a.hex_9d.Thm_GlobalTheory_OverLat_locLat_mono
import Theorems.hex_36.hex_87.Thm_GlobalTheory_OverLat_approx_one
import Theorems.hex_61.hex_b7.Thm_GlobalTheory_OverLat_nsmul_mem
import Theorems.hex_ab.hex_a2.Thm_GlobalTheory_OverLat_finite_dualLb
import Theorems.hex_50.hex_1c.Thm_GlobalTheory_OverLat_le_overLat
import Theorems.hex_88.hex_47.Thm_GlobalTheory_OverLat_overLat_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
namespace GlobalTheory.OverLat
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat) (e)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (A.T : 𝓞 F) ∈ v.asIdeal) (y) :
    y ∈ locLat v (overLat L e) ↔ y ∈ locLat v (dualLb L) ∧ e v hv • y ∈ locLat v L.Lb := by
  constructor
  · intro hy
    refine ⟨locLat_mono v (overLat_le L e) hy, ?_⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact hx.2 v hv
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx, h3, h4⟩ := approx_one (finite_dualLb L) A.T_prime.ne_zero (nsmul_mem L) v y h1
    have hxN : x ∈ overLat L e := ⟨hx, fun w hw => by
      by_cases hwv : w = v
      · subst hwv
        have := sub_mem h2 (Submodule.smul_mem _ (e w hv) h3)
        rwa [← smul_sub, sub_sub_cancel] at this
      · exact Submodule.smul_mem _ _ (h4 w hwv)⟩
    have := add_mem (locLat_mono v (le_overLat L e) h3) (loc_mem v hxN)
    rwa [sub_add_cancel] at this
end GlobalTheory.OverLat
