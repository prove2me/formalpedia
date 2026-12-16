-- Prove2me | solution 1 for GlobalTheory.TwU.MuUnr.val_afIso_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:35.018282+00:00
-- url     : https://prove2.me/submissions/039c2245-43b2-4979-aee9-916377236ef0

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_80.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfFibres
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.MuUnr
open GlobalTheory.Mem.Col2 (afIso afIso_tmul_one mem_rInt_iff)
namespace GlobalTheory.TwU.MuUnr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {x : (AfE F E)ˣ} (hx : x ∈ intU F E) (P : HeightOneSpectrum (𝓞 E)) : Valued.v (afIso F E (x : AfE F E) P) = 1 := by
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ x).1 hx
  have a1 := (mem_rInt_iff F E _).1 h1 P
  have a2 := (mem_rInt_iff F E _).1 h2 P
  have e : afIso F E (x : AfE F E) P * afIso F E ((x⁻¹ : (AfE F E)ˣ) : AfE F E) P = 1 := by
    rw [show afIso F E (x : AfE F E) P * afIso F E ((x⁻¹ : (AfE F E)ˣ) : AfE F E) P =
      (afIso F E (x : AfE F E) * afIso F E ((x⁻¹ : (AfE F E)ˣ) : AfE F E)) P from rfl, ← map_mul, Units.mul_inv, map_one]; rfl
  have e2 := congrArg Valued.v e
  rw [map_mul, map_one] at e2
  exact le_antisymm a1 (by
    by_contra hlt
    push_neg at hlt
    have := mul_le_mul' (le_refl (Valued.v (afIso F E (x : AfE F E) P))) a2
    rw [mul_one, e2] at this
    exact not_le.2 hlt this)
end GlobalTheory.TwU.MuUnr
