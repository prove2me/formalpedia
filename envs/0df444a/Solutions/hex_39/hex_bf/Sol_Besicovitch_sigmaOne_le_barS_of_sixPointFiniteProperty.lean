-- Prove2me | solution 1 for Besicovitch.sigmaOne_le_barS_of_sixPointFiniteProperty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:30.38614+00:00
-- url     : https://prove2.me/submissions/d6449b69-5846-494e-b663-9bc58ff16bcf

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
public import Theorems.hex_8f.hex_7c.Thm_Besicovitch_BesicovitchPairCondition_sigmaOne_le
public import Theorems.hex_a5.hex_09.Thm_Besicovitch_SixPointFiniteProperty_sigmaOne_le
public import Theorems.hex_02.hex_4f.Thm_Besicovitch_barS_lt_one
public import Theorems.hex_e2.hex_8b.Thm_Besicovitch_barS_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
namespace Besicovitch
theorem _root_.solution
    (hfinite : SixPointFiniteProperty E barS) :
    sigmaOne E ≤ barS :=
  hfinite.sigmaOne_le barS_pos barS_lt_one
end Besicovitch
