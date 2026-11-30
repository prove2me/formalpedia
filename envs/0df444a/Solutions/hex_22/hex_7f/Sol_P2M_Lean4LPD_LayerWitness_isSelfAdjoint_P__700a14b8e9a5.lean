-- Prove2me | solution 1 for P2M_Lean4LPD_LayerWitness_isSelfAdjoint_P__700a14b8e9a5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:13:34.598831+00:00
-- url     : https://prove2.me/submissions/94e68062-d4fc-4395-a29b-8b0bfeac6ca2

module
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
public import Theorems.hex_24.hex_6a.Thm_Lean4LPD_PauliString_isSelfAdjoint_iff_phase


set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.LayerWitness
open PauliString
namespace Lean4LPD.LayerWitness
theorem _root_.solution : IsSelfAdjoint P₆ := isSelfAdjoint_iff_phase.2 (by decide)
end Lean4LPD.LayerWitness
