-- Prove2me | solution 1 for GlobalTheory.TwU.AtTrue.std_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:10.179144+00:00
-- url     : https://prove2.me/submissions/13d001f6-4be7-472c-82f6-c08117cc1b48

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelTwistTrivialLocalMove
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_f9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsReadingStepMoveBasePointsOneOffLevelPrime
import Theorems.hex_bd.hex_c3.Thm_GlobalTheory_TwU_MoveOff_carries_move
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.AtTrue
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwU.AtTrue
theorem _root_.solution {B : Base} {n : ℕ} (T : ℕ) (k k' : GA B n)
    (hk' : ∀ v : HeightOneSpectrum (𝓞 B.host.F), (T : 𝓞 B.host.F) ∉ v.asIdeal →
      bc (prV (E := B.host.E) v) k' = bc (prV (E := B.host.E) v) k)
    (hone : ∀ v : HeightOneSpectrum (𝓞 B.host.F), (T : 𝓞 B.host.F) ∈ v.asIdeal → bc (prV (E := B.host.E) v) k' = 1)
    (hU : k' ∈ Formalism.L2.Herm.UstdAf B.sp.cm n)
    (h : ∃ p : DecoF B.fields.E n ∅ ∅ ∅, PtOf k p ∧ p.deco.1.N = stdLat B.fields.E n) :
    ∃ p : DecoF B.fields.E n ∅ ∅ ∅, PtOf (k'⁻¹ * k) p ∧ p.deco.1.N = stdLat B.fields.E n := by
  obtain ⟨p, hp, hN⟩ := h
  refine ⟨p, ⟨mul_mem (inv_mem hU) hp.uni, ?_, fun P => absurd P.2 (Finset.notMem_empty _),
    fun P => absurd P.2 (Finset.notMem_empty _), fun P => absurd P.2 (Finset.notMem_empty _)⟩, hN⟩
  have hl := hp.lat
  rw [hN] at hl ⊢
  exact GlobalTheory.TwU.MoveOff.carries_move T k k' hk' hone hl
end GlobalTheory.TwU.AtTrue
